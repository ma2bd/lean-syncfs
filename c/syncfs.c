/*
 * lean-syncfs — Minimal Crash-Safe POSIX File & Directory Durability for Lean 4.
 *
 * Pure POSIX C11 + <lean/lean.h>. Zero external C library dependencies.
 * Target platforms: Linux and macOS (Darwin).
 *
 * Durability semantics:
 *   - Linux:
 *       * syncData (.full / .barrier): fdatasync(2)
 *       * syncAll  (.full / .barrier): fsync(2)
 *       * syncDir  (.full / .barrier): fsync(2) on O_DIRECTORY fd
 *   - macOS (__APPLE__):
 *       * .full:    fcntl(fd, F_FULLFSYNC), falling back to fsync(2) ONLY on
 *                   ENOTSUP / EINVAL / ENOTTY (e.g., virtual/tmpfs/NFS mounts).
 *       * .barrier: fcntl(fd, F_BARRIERFSYNC) if defined (same fallback to fsync(2)),
 *                   else fsync(2).
 *   - .none (all platforms): no-op (benchmarks / ephemeral tests only).
 *
 * ABI safety:
 *   SyncFile is backed by an opaque lean_external_class owning a heap-allocated
 *   `syncfs_file_t { int fd; }` (never touching Lean's internal IO.FS.Handle).
 *   Single-owner handle; auto-closed on GC; idempotent explicit close.
 */

#if defined(__APPLE__)
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE
#endif
#else
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>

#include <lean/lean.h>

/* SyncMode enum discriminants matching Lean's `SyncFs.SyncMode` */
enum {
    SYNCFS_MODE_FULL    = 0,
    SYNCFS_MODE_BARRIER = 1,
    SYNCFS_MODE_NONE    = 2
};

/* Cap single read/write/writev byte counts safely below 2 GiB (Linux/macOS limit). */
#define SYNCFS_MAX_RW_CHUNK ((size_t)0x7ffff000u)

/* Stack-allocated iovec batch size for writev(2), guaranteed <= IOV_MAX. */
#if defined(IOV_MAX) && (IOV_MAX < 64)
#define SYNCFS_IOV_BATCH IOV_MAX
#else
#define SYNCFS_IOV_BATCH 64
#endif

/* Maximum retries on EEXIST when generating a unique temporary filename. */
#define SYNCFS_TMP_MAX_RETRIES 128

typedef struct {
    int fd;
    bool is_append;
} syncfs_file_t;

static _Atomic(lean_external_class *) g_syncfs_file_class = NULL;
static _Atomic uint64_t g_syncfs_tmp_counter = 0;

/* ------------------------------------------------------------------------- */
/* External class lifecycle                                                  */
/* ------------------------------------------------------------------------- */

static void syncfs_file_finalizer(void * data) {
    syncfs_file_t * f = (syncfs_file_t *)data;
    if (f != NULL) {
        if (f->fd >= 0) {
            /* Do NOT retry close(2) on EINTR (fd is already closed on Linux). */
            (void)close(f->fd);
            f->fd = -1;
        }
        free(f);
    }
}

static void syncfs_file_foreach(void * data, b_lean_obj_arg fn) {
    (void)data;
    (void)fn;
}

static lean_external_class * syncfs_get_file_class(void) {
    lean_external_class * cls = atomic_load_explicit(&g_syncfs_file_class, memory_order_acquire);
    if (cls == NULL) {
        cls = lean_register_external_class(syncfs_file_finalizer, syncfs_file_foreach);
        lean_external_class * expected = NULL;
        if (!atomic_compare_exchange_strong_explicit(
                &g_syncfs_file_class, &expected, cls,
                memory_order_acq_rel, memory_order_acquire)) {
            cls = expected;
        }
    }
    return cls;
}

static lean_obj_res syncfs_mk_errno(int errnum, b_lean_obj_arg fname) {
    return lean_io_result_mk_error(lean_decode_io_error(errnum, fname));
}

static lean_obj_res syncfs_wrap_fd(int fd, bool is_append) {
    syncfs_file_t * f = (syncfs_file_t *)malloc(sizeof(syncfs_file_t));
    if (f == NULL) {
        int saved = errno ? errno : ENOMEM;
        (void)close(fd);
        return syncfs_mk_errno(saved, NULL);
    }
    f->fd = fd;
    f->is_append = is_append;
    lean_object * obj = lean_alloc_external(syncfs_get_file_class(), f);
    return lean_io_result_mk_ok(obj);
}

static bool syncfs_extract_file(b_lean_obj_arg file_obj, syncfs_file_t ** out_file) {
    syncfs_file_t * f = (syncfs_file_t *)lean_get_external_data(file_obj);
    if (f == NULL || f->fd < 0) {
        return false;
    }
    *out_file = f;
    return true;
}

static bool syncfs_extract_fd(b_lean_obj_arg file_obj, int * out_fd) {
    syncfs_file_t * f = NULL;
    if (!syncfs_extract_file(file_obj, &f)) {
        return false;
    }
    *out_fd = f->fd;
    return true;
}

/* Reject paths containing embedded NUL bytes, matching Lean's IO.FS.Handle.mk. */
static bool syncfs_validate_path(b_lean_obj_arg path_obj, const char ** out_cstr) {
    const char * s = lean_string_cstr(path_obj);
    size_t sz = lean_string_size(path_obj);
    if (sz == 0 || strlen(s) != sz - 1) {
        return false;
    }
    *out_cstr = s;
    return true;
}

/* Check that a uint64_t offset/length fits non-negatively in POSIX off_t. */
static bool syncfs_u64_to_off_t(uint64_t v, off_t * out) {
    /* POSIX off_t is signed; max positive value fits in (uint64_t)INT64_MAX on 64-bit,
       and (sizeof(off_t) == 4) -> INT32_MAX on 32-bit without LFS. */
    uint64_t max_off = (sizeof(off_t) >= 8) ? (uint64_t)INT64_MAX : (uint64_t)INT32_MAX;
    if (v > max_off) {
        return false;
    }
    *out = (off_t)v;
    return true;
}

/* ------------------------------------------------------------------------- */
/* Low-level POSIX helpers (EINTR retries, partial I/O, durability barriers) */
/* ------------------------------------------------------------------------- */

static int syncfs_open_retry(const char * path, int flags, mode_t mode) {
    int fd;
    do {
        fd = open(path, flags | O_CLOEXEC, mode);
    } while (fd < 0 && errno == EINTR);
    return fd;
}

static int syncfs_fsync_retry(int fd) {
    int rc;
    do {
        rc = fsync(fd);
    } while (rc < 0 && errno == EINTR);
    return rc;
}

#if !defined(__APPLE__)
static int syncfs_fdatasync_retry(int fd) {
    int rc;
    do {
        rc = fdatasync(fd);
    } while (rc < 0 && errno == EINTR);
    return rc;
}
#endif

#if defined(__APPLE__)
static int syncfs_fcntl_sync_retry(int fd, int cmd) {
    int rc;
    do {
        rc = fcntl(fd, cmd);
    } while (rc < 0 && errno == EINTR);
    return rc;
}

static bool syncfs_is_fullfsync_unsupported(int err) {
    return err == ENOTSUP || err == EINVAL || err == ENOTTY;
}
#endif

/*
 * Platform durability barrier on an open fd.
 * Returns 0 on success, -1 on failure with errno preserved.
 */
static int syncfs_sync_fd(int fd, uint8_t mode, bool data_only) {
    if (mode == SYNCFS_MODE_NONE) {
        return 0;
    }
    if (mode != SYNCFS_MODE_FULL && mode != SYNCFS_MODE_BARRIER) {
        errno = EINVAL;
        return -1;
    }

#if defined(__APPLE__)
    (void)data_only;
    if (mode == SYNCFS_MODE_FULL) {
        if (syncfs_fcntl_sync_retry(fd, F_FULLFSYNC) == 0) {
            return 0;
        }
        if (syncfs_is_fullfsync_unsupported(errno)) {
            return syncfs_fsync_retry(fd);
        }
        return -1;
    } else {
        /* SYNCFS_MODE_BARRIER */
#ifdef F_BARRIERFSYNC
        if (syncfs_fcntl_sync_retry(fd, F_BARRIERFSYNC) == 0) {
            return 0;
        }
        if (syncfs_is_fullfsync_unsupported(errno)) {
            return syncfs_fsync_retry(fd);
        }
        return -1;
#else
        return syncfs_fsync_retry(fd);
#endif
    }
#else
    if (data_only) {
        return syncfs_fdatasync_retry(fd);
    } else {
        return syncfs_fsync_retry(fd);
    }
#endif
}

static int syncfs_write_all_fd(int fd, const uint8_t * buf, size_t len) {
    size_t offset = 0;
    while (offset < len) {
        size_t rem = len - offset;
        size_t chunk = rem > SYNCFS_MAX_RW_CHUNK ? SYNCFS_MAX_RW_CHUNK : rem;
        ssize_t n;
        do {
            n = write(fd, buf + offset, chunk);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            return -1;
        }
        if (n == 0) {
            errno = EIO;
            return -1;
        }
        offset += (size_t)n;
    }
    return 0;
}

static int syncfs_writev_batch(int fd, struct iovec * iovs, int count) {
    int idx = 0;
    while (idx < count) {
        ssize_t n;
        do {
            n = writev(fd, iovs + idx, count - idx);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            return -1;
        }
        if (n == 0) {
            errno = EIO;
            return -1;
        }
        size_t written = (size_t)n;
        while (idx < count && written > 0) {
            if (written >= iovs[idx].iov_len) {
                written -= iovs[idx].iov_len;
                idx++;
            } else {
                iovs[idx].iov_base = (uint8_t *)iovs[idx].iov_base + written;
                iovs[idx].iov_len -= written;
                written = 0;
            }
        }
    }
    return 0;
}

/*
 * Write all ByteArrays in `chunks` via batched writev(2), with zero copying
 * and zero concatenation. Handles empty arrays, empty chunks, partial writev,
 * EINTR, IOV_MAX chunking, and per-syscall byte count limits.
 */
static int syncfs_writev_all_fd(int fd, b_lean_obj_arg chunks) {
    size_t num_chunks = lean_array_size(chunks);
    struct iovec iovs[SYNCFS_IOV_BATCH];
    int iov_count = 0;
    size_t batch_bytes = 0;

    for (size_t i = 0; i < num_chunks; i++) {
        b_lean_obj_arg ba = lean_array_get_core(chunks, i);
        size_t sz = lean_sarray_size(ba);
        if (sz == 0) {
            continue;
        }
        uint8_t * ptr = lean_sarray_cptr(ba);
        size_t pos = 0;

        while (pos < sz) {
            size_t avail = SYNCFS_MAX_RW_CHUNK - batch_bytes;
            if (iov_count == SYNCFS_IOV_BATCH || avail == 0) {
                if (syncfs_writev_batch(fd, iovs, iov_count) != 0) {
                    return -1;
                }
                iov_count = 0;
                batch_bytes = 0;
                avail = SYNCFS_MAX_RW_CHUNK;
            }

            size_t take = sz - pos;
            if (take > avail) {
                take = avail;
            }
            iovs[iov_count].iov_base = ptr + pos;
            iovs[iov_count].iov_len = take;
            iov_count++;
            batch_bytes += take;
            pos += take;
        }
    }

    if (iov_count > 0) {
        if (syncfs_writev_batch(fd, iovs, iov_count) != 0) {
            return -1;
        }
    }
    return 0;
}

static int syncfs_pwrite_all_fd(int fd, uint64_t offset, const uint8_t * buf, size_t len) {
    off_t pos;
    if (!syncfs_u64_to_off_t(offset, &pos)) {
        errno = EINVAL;
        return -1;
    }
    size_t written = 0;
    while (written < len) {
        size_t rem = len - written;
        size_t chunk = rem > SYNCFS_MAX_RW_CHUNK ? SYNCFS_MAX_RW_CHUNK : rem;
        off_t cur_off;
        if ((uint64_t)written > UINT64_MAX - offset ||
            !syncfs_u64_to_off_t(offset + (uint64_t)written, &cur_off)) {
            errno = EOVERFLOW;
            return -1;
        }
        ssize_t n;
        do {
            n = pwrite(fd, buf + written, chunk, cur_off);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            return -1;
        }
        if (n == 0) {
            errno = EIO;
            return -1;
        }
        written += (size_t)n;
    }
    return 0;
}

static int syncfs_sync_dir_cstr(const char * dir_path, uint8_t mode) {
    if (mode == SYNCFS_MODE_NONE) {
        return 0;
    }
    const char * target = (dir_path[0] == '\0') ? "." : dir_path;
    int fd = syncfs_open_retry(target, O_RDONLY | O_DIRECTORY, 0);
    if (fd < 0) {
        return -1;
    }
    int rc = syncfs_sync_fd(fd, mode, false);
    int saved = errno;
    int close_rc = close(fd); /* Do NOT retry close on EINTR */
    if (rc != 0) {
        errno = saved;
        return -1;
    }
    if (close_rc != 0) {
        return -1;
    }
    return 0;
}

/* ------------------------------------------------------------------------- */
/* SyncFile FFI entrypoints                                                  */
/* ------------------------------------------------------------------------- */

static lean_obj_res syncfs_open_with_flags(b_lean_obj_arg path_obj, int flags, uint32_t mode) {
    const char * path = NULL;
    if (!syncfs_validate_path(path_obj, &path)) {
        return syncfs_mk_errno(EINVAL, path_obj);
    }
    int fd = syncfs_open_retry(path, flags, (mode_t)mode);
    if (fd < 0) {
        return syncfs_mk_errno(errno, path_obj);
    }
    return syncfs_wrap_fd(fd, (flags & O_APPEND) != 0);
}

LEAN_EXPORT lean_obj_res syncfs_open_append(b_lean_obj_arg path_obj, uint32_t mode) {
    return syncfs_open_with_flags(path_obj, O_WRONLY | O_APPEND | O_CREAT, mode);
}

LEAN_EXPORT lean_obj_res syncfs_open_read_write_append(b_lean_obj_arg path_obj, uint32_t mode) {
    return syncfs_open_with_flags(path_obj, O_RDWR | O_APPEND | O_CREAT, mode);
}

LEAN_EXPORT lean_obj_res syncfs_open_create_trunc(b_lean_obj_arg path_obj, uint32_t mode) {
    return syncfs_open_with_flags(path_obj, O_RDWR | O_CREAT | O_TRUNC, mode);
}

LEAN_EXPORT lean_obj_res syncfs_open_read_write(b_lean_obj_arg path_obj, uint32_t mode) {
    return syncfs_open_with_flags(path_obj, O_RDWR | O_CREAT, mode);
}

LEAN_EXPORT lean_obj_res syncfs_open_read_only(b_lean_obj_arg path_obj) {
    return syncfs_open_with_flags(path_obj, O_RDONLY, 0);
}

LEAN_EXPORT lean_obj_res syncfs_write_all(b_lean_obj_arg file_obj, b_lean_obj_arg data) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    size_t len = lean_sarray_size(data);
    if (len > 0) {
        const uint8_t * ptr = lean_sarray_cptr(data);
        if (syncfs_write_all_fd(fd, ptr, len) != 0) {
            return syncfs_mk_errno(errno, NULL);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_writev_all(b_lean_obj_arg file_obj, b_lean_obj_arg chunks) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    if (syncfs_writev_all_fd(fd, chunks) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_sync_data(b_lean_obj_arg file_obj, uint8_t mode) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    if (syncfs_sync_fd(fd, mode, true) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_sync_all(b_lean_obj_arg file_obj, uint8_t mode) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    if (syncfs_sync_fd(fd, mode, false) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_write_all_and_sync(
    b_lean_obj_arg file_obj, b_lean_obj_arg data, uint8_t mode
) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    size_t len = lean_sarray_size(data);
    if (len > 0) {
        const uint8_t * ptr = lean_sarray_cptr(data);
        if (syncfs_write_all_fd(fd, ptr, len) != 0) {
            return syncfs_mk_errno(errno, NULL);
        }
    }
    if (syncfs_sync_fd(fd, mode, true) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_writev_all_and_sync(
    b_lean_obj_arg file_obj, b_lean_obj_arg chunks, uint8_t mode
) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    if (syncfs_writev_all_fd(fd, chunks) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    if (syncfs_sync_fd(fd, mode, true) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_pread(b_lean_obj_arg file_obj, uint64_t offset, size_t len) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    off_t pos;
    if (!syncfs_u64_to_off_t(offset, &pos)) {
        return syncfs_mk_errno(EINVAL, NULL);
    }
    if (lean_alloc_sarray_would_overflow(1, len)) {
        return syncfs_mk_errno(ENOMEM, NULL);
    }

    lean_obj_res ba = lean_alloc_sarray(1, 0, len);
    uint8_t * buf = lean_sarray_cptr(ba);
    size_t total = 0;

    while (total < len) {
        size_t rem = len - total;
        size_t chunk = rem > SYNCFS_MAX_RW_CHUNK ? SYNCFS_MAX_RW_CHUNK : rem;
        off_t cur_off;
        if ((uint64_t)total > UINT64_MAX - offset ||
            !syncfs_u64_to_off_t(offset + (uint64_t)total, &cur_off)) {
            lean_dec(ba);
            return syncfs_mk_errno(EOVERFLOW, NULL);
        }
        ssize_t n;
        do {
            n = pread(fd, buf + total, chunk, cur_off);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            int saved = errno;
            lean_dec(ba);
            return syncfs_mk_errno(saved, NULL);
        }
        if (n == 0) {
            break; /* EOF */
        }
        total += (size_t)n;
    }

    lean_sarray_set_size(ba, total);
    return lean_io_result_mk_ok(ba);
}

LEAN_EXPORT lean_obj_res syncfs_pwrite_all(
    b_lean_obj_arg file_obj, uint64_t offset, b_lean_obj_arg data
) {
    syncfs_file_t * f = NULL;
    if (!syncfs_extract_file(file_obj, &f)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    if (f->is_append) {
        /* Reject pwrite on O_APPEND handles to prevent Linux/macOS divergence
           (Linux pwrite(2) ignores offset on O_APPEND, while macOS honors it). */
        return syncfs_mk_errno(EINVAL, NULL);
    }
    int fd = f->fd;
    size_t len = lean_sarray_size(data);
    if (len > 0) {
        const uint8_t * ptr = lean_sarray_cptr(data);
        if (syncfs_pwrite_all_fd(fd, offset, ptr, len) != 0) {
            return syncfs_mk_errno(errno, NULL);
        }
    } else {
        off_t pos;
        if (!syncfs_u64_to_off_t(offset, &pos)) {
            return syncfs_mk_errno(EINVAL, NULL);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_size(b_lean_obj_arg file_obj) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    struct stat st;
    int rc;
    do {
        rc = fstat(fd, &st);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    if (st.st_size < 0) {
        return syncfs_mk_errno(EIO, NULL);
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)st.st_size));
}

LEAN_EXPORT lean_obj_res syncfs_truncate(b_lean_obj_arg file_obj, uint64_t len) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    off_t target_len;
    if (!syncfs_u64_to_off_t(len, &target_len)) {
        return syncfs_mk_errno(EINVAL, NULL);
    }
    int rc;
    do {
        rc = ftruncate(fd, target_len);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_close(b_lean_obj_arg file_obj) {
    syncfs_file_t * f = (syncfs_file_t *)lean_get_external_data(file_obj);
    if (f == NULL || f->fd < 0) {
        /* Idempotent close */
        return lean_io_result_mk_ok(lean_box(0));
    }
    int fd = f->fd;
    /* Mark closed before calling close(2) so a failed close is never retried. */
    f->fd = -1;
    if (close(fd) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

static int syncfs_flock_retry(int fd, int op) {
    int rc;
    do {
        rc = flock(fd, op);
    } while (rc < 0 && errno == EINTR);
    return rc;
}

LEAN_EXPORT lean_obj_res syncfs_lock(b_lean_obj_arg file_obj, uint8_t exclusive) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    int op = exclusive ? LOCK_EX : LOCK_SH;
    if (syncfs_flock_retry(fd, op) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_try_lock(b_lean_obj_arg file_obj, uint8_t exclusive) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    int op = (exclusive ? LOCK_EX : LOCK_SH) | LOCK_NB;
    if (syncfs_flock_retry(fd, op) != 0) {
        if (errno == EWOULDBLOCK || errno == EAGAIN) {
            return lean_io_result_mk_ok(lean_box(0)); /* Bool.false */
        }
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(1)); /* Bool.true */
}

LEAN_EXPORT lean_obj_res syncfs_unlock(b_lean_obj_arg file_obj) {
    int fd;
    if (!syncfs_extract_fd(file_obj, &fd)) {
        return syncfs_mk_errno(EBADF, NULL);
    }
    if (syncfs_flock_retry(fd, LOCK_UN) != 0) {
        return syncfs_mk_errno(errno, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* ------------------------------------------------------------------------- */
/* Path-based sync and atomic replacement FFI entrypoints                    */
/* ------------------------------------------------------------------------- */

LEAN_EXPORT lean_obj_res syncfs_sync_file(b_lean_obj_arg path_obj, uint8_t mode) {
    const char * path = NULL;
    if (!syncfs_validate_path(path_obj, &path)) {
        return syncfs_mk_errno(EINVAL, path_obj);
    }
    if (mode == SYNCFS_MODE_NONE) {
        return lean_io_result_mk_ok(lean_box(0));
    }

    int fd = syncfs_open_retry(path, O_RDONLY, 0);
    if (fd < 0 && errno == EACCES) {
        /* Fallback for write-only files or filesystems requiring writable fd. */
        fd = syncfs_open_retry(path, O_RDWR, 0);
        if (fd < 0 && errno == EACCES) {
            fd = syncfs_open_retry(path, O_WRONLY, 0);
        }
    }
    if (fd < 0) {
        return syncfs_mk_errno(errno, path_obj);
    }

    int rc = syncfs_sync_fd(fd, mode, false);
    if (rc != 0 && (errno == EBADF || errno == EINVAL)) {
        /* Some filesystems reject fsync on O_RDONLY descriptors; retry O_RDWR. */
        int orig_err = errno;
        int rw_fd = syncfs_open_retry(path, O_RDWR, 0);
        if (rw_fd >= 0) {
            (void)close(fd);
            fd = rw_fd;
            rc = syncfs_sync_fd(fd, mode, false);
        } else {
            errno = orig_err;
        }
    }

    int saved = errno;
    int close_rc = close(fd);
    if (rc != 0) {
        return syncfs_mk_errno(saved, path_obj);
    }
    if (close_rc != 0) {
        return syncfs_mk_errno(errno, path_obj);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res syncfs_sync_dir(b_lean_obj_arg dir_obj, uint8_t mode) {
    const char * dir_path = NULL;
    if (!syncfs_validate_path(dir_obj, &dir_path)) {
        return syncfs_mk_errno(EINVAL, dir_obj);
    }
    if (syncfs_sync_dir_cstr(dir_path, mode) != 0) {
        return syncfs_mk_errno(errno, dir_obj);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Extract the parent directory of `path` into a newly allocated C string.
 * Returns "." when `path` contains no '/'. Returns "/" when the last '/' is at index 0.
 */
static char * syncfs_parent_dir_dup(const char * path) {
    const char * slash = strrchr(path, '/');
    if (slash == NULL) {
        char * dot = (char *)malloc(2);
        if (dot != NULL) {
            dot[0] = '.';
            dot[1] = '\0';
        }
        return dot;
    }
    if (slash == path) {
        char * root = (char *)malloc(2);
        if (root != NULL) {
            root[0] = '/';
            root[1] = '\0';
        }
        return root;
    }
    size_t len = (size_t)(slash - path);
    char * parent = (char *)malloc(len + 1);
    if (parent != NULL) {
        memcpy(parent, path, len);
        parent[len] = '\0';
    }
    return parent;
}

LEAN_EXPORT lean_obj_res syncfs_atomic_rename(
    b_lean_obj_arg src_obj, b_lean_obj_arg dst_obj, uint8_t mode
) {
    const char * src = NULL;
    const char * dst = NULL;
    if (!syncfs_validate_path(src_obj, &src)) {
        return syncfs_mk_errno(EINVAL, src_obj);
    }
    if (!syncfs_validate_path(dst_obj, &dst)) {
        return syncfs_mk_errno(EINVAL, dst_obj);
    }
    if (mode != SYNCFS_MODE_FULL && mode != SYNCFS_MODE_BARRIER && mode != SYNCFS_MODE_NONE) {
        return syncfs_mk_errno(EINVAL, dst_obj);
    }

    char * parent_dst = NULL;
    char * parent_src = NULL;
    if (mode != SYNCFS_MODE_NONE) {
        parent_dst = syncfs_parent_dir_dup(dst);
        parent_src = syncfs_parent_dir_dup(src);
        if (parent_dst == NULL || parent_src == NULL) {
            free(parent_dst);
            free(parent_src);
            return syncfs_mk_errno(ENOMEM, dst_obj);
        }
    }

    if (rename(src, dst) != 0) {
        int saved = errno;
        free(parent_dst);
        free(parent_src);
        return syncfs_mk_errno(saved, dst_obj);
    }

    if (mode != SYNCFS_MODE_NONE) {
        int rc = syncfs_sync_dir_cstr(parent_dst, mode);
        int saved = errno;
        if (rc == 0 && strcmp(parent_src, parent_dst) != 0) {
            /* Cross-directory rename: also sync src's parent so removal of src is durable. */
            rc = syncfs_sync_dir_cstr(parent_src, mode);
            saved = errno;
        }
        free(parent_dst);
        free(parent_src);
        if (rc != 0) {
            return syncfs_mk_errno(saved, dst_obj);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Shared implementation for atomicWriteFile (is_vectored = false) and
 * atomicWriteFilev (is_vectored = true):
 *   1. Create unique temp file in same parent directory (O_CREAT|O_EXCL|O_WRONLY|O_CLOEXEC, file_mode)
 *   2. Write all bytes (writeAll / writevAll)
 *   3. syncAll on temp fd
 *   4. close temp fd (checking return value)
 *   5. rename(tmpPath, targetPath)
 *   6. syncDir(parentDir)
 *
 * On any error before rename succeeds, closes fd (if open) and unlinks tmpPath
 * while preserving the original errno.
 */
static lean_obj_res syncfs_atomic_write_impl(
    b_lean_obj_arg path_obj, b_lean_obj_arg payload,
    uint8_t mode, uint32_t file_mode, bool is_vectored
) {
    const char * target = NULL;
    if (!syncfs_validate_path(path_obj, &target)) {
        return syncfs_mk_errno(EINVAL, path_obj);
    }
    size_t target_len = strlen(target);
    if (target_len == 0) {
        return syncfs_mk_errno(ENOENT, path_obj);
    }
    if (target[target_len - 1] == '/') {
        return syncfs_mk_errno(EISDIR, path_obj);
    }
    if (mode != SYNCFS_MODE_FULL && mode != SYNCFS_MODE_BARRIER && mode != SYNCFS_MODE_NONE) {
        return syncfs_mk_errno(EINVAL, path_obj);
    }

    char * parent = syncfs_parent_dir_dup(target);
    if (parent == NULL) {
        return syncfs_mk_errno(ENOMEM, path_obj);
    }

    size_t parent_len = strlen(parent);
    bool parent_ends_slash = (parent_len > 0 && parent[parent_len - 1] == '/');
    /* Format: <parent>[/].syncfs.<pid>.<counter>.tmp */
    size_t tmp_cap = parent_len + 64;
    char * tmp_path = (char *)malloc(tmp_cap);
    if (tmp_path == NULL) {
        free(parent);
        return syncfs_mk_errno(ENOMEM, path_obj);
    }

    unsigned long pid = (unsigned long)getpid();
    int fd = -1;
    int saved_errno = 0;

    for (int attempt = 0; attempt < SYNCFS_TMP_MAX_RETRIES; attempt++) {
        uint64_t seq = atomic_fetch_add_explicit(&g_syncfs_tmp_counter, 1, memory_order_relaxed);
        int written = snprintf(
            tmp_path, tmp_cap, "%s%s.syncfs.%lu.%llu.tmp",
            parent, parent_ends_slash ? "" : "/",
            pid, (unsigned long long)seq
        );
        if (written < 0 || (size_t)written >= tmp_cap) {
            saved_errno = ENAMETOOLONG;
            free(tmp_path);
            free(parent);
            return syncfs_mk_errno(saved_errno, path_obj);
        }

        fd = syncfs_open_retry(tmp_path, O_CREAT | O_EXCL | O_WRONLY, (mode_t)file_mode);
        if (fd >= 0) {
            break;
        }
        if (errno != EEXIST) {
            saved_errno = errno;
            free(tmp_path);
            free(parent);
            return syncfs_mk_errno(saved_errno, path_obj);
        }
    }

    if (fd < 0) {
        free(tmp_path);
        free(parent);
        return syncfs_mk_errno(EEXIST, path_obj);
    }

    int rc = 0;
    if (is_vectored) {
        rc = syncfs_writev_all_fd(fd, payload);
    } else {
        size_t len = lean_sarray_size(payload);
        if (len > 0) {
            rc = syncfs_write_all_fd(fd, lean_sarray_cptr(payload), len);
        }
    }
    if (rc != 0) {
        saved_errno = errno;
        goto cleanup_unlink;
    }

    if (syncfs_sync_fd(fd, mode, false) != 0) {
        saved_errno = errno;
        goto cleanup_unlink;
    }

    {
        int close_fd = fd;
        fd = -1;
        if (close(close_fd) != 0) {
            saved_errno = errno;
            goto cleanup_unlink;
        }
    }

    if (rename(tmp_path, target) != 0) {
        saved_errno = errno;
        goto cleanup_unlink;
    }

    /* Rename succeeded; tmp_path no longer exists. Sync parent directory. */
    if (syncfs_sync_dir_cstr(parent, mode) != 0) {
        saved_errno = errno;
        free(tmp_path);
        free(parent);
        return syncfs_mk_errno(saved_errno, path_obj);
    }

    free(tmp_path);
    free(parent);
    return lean_io_result_mk_ok(lean_box(0));

cleanup_unlink:
    if (fd >= 0) {
        (void)close(fd);
        fd = -1;
    }
    (void)unlink(tmp_path);
    free(tmp_path);
    free(parent);
    return syncfs_mk_errno(saved_errno, path_obj);
}

LEAN_EXPORT lean_obj_res syncfs_atomic_write_file(
    b_lean_obj_arg path_obj, b_lean_obj_arg data, uint8_t mode, uint32_t file_mode
) {
    return syncfs_atomic_write_impl(path_obj, data, mode, file_mode, false);
}

LEAN_EXPORT lean_obj_res syncfs_atomic_write_filev(
    b_lean_obj_arg path_obj, b_lean_obj_arg chunks, uint8_t mode, uint32_t file_mode
) {
    return syncfs_atomic_write_impl(path_obj, chunks, mode, file_mode, true);
}
