/*
 * Syscall fault-injection & edge-case unit tests for c/syncfs.c.
 *
 * Linked ONLY into the `syncfs-test` executable (never into `SyncFs` or `libsyncfs.a`).
 * Includes the real `../c/syncfs.c` under file-local `static` linkage with controllable
 * POSIX syscall mocks so every EINTR retry, partial write/writev/pread/pwrite split,
 * close(2) non-retry, macOS F_FULLFSYNC/F_BARRIERFSYNC fallback, Linux fdatasync vs fsync,
 * syncFile fallback, and atomicWriteFile errno-preserving cleanup path is deterministically
 * tested against the real Lean 4.36 runtime.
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
#include <stdarg.h>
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

/* ------------------------------------------------------------------------- */
/* Real-OS test helpers (exposed to Lean Tests/Main.lean)                    */
/* ------------------------------------------------------------------------- */

/* Return POSIX file mode bits (st_mode & 07777) for verifying open(..., mode). */
LEAN_EXPORT lean_obj_res syncfs_test_file_mode(b_lean_obj_arg path_obj) {
    const char * path = lean_string_cstr(path_obj);
    struct stat st;
    if (stat(path, &st) != 0) {
        return lean_io_result_mk_error(lean_decode_io_error(errno, path_obj));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(st.st_mode & 07777)));
}

/* Return current process umask without permanently altering it. */
LEAN_EXPORT lean_obj_res syncfs_test_get_umask(void) {
    mode_t m = umask(0);
    (void)umask(m);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)m));
}

/* Change working directory (used in a single-threaded subtest with finally restore). */
LEAN_EXPORT lean_obj_res syncfs_test_chdir(b_lean_obj_arg dir_obj) {
    const char * dir = lean_string_cstr(dir_obj);
    if (chdir(dir) != 0) {
        return lean_io_result_mk_error(lean_decode_io_error(errno, dir_obj));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* ------------------------------------------------------------------------- */
/* Controllable POSIX syscall mock harness                                   */
/* ------------------------------------------------------------------------- */

#define MOCK_BUF_CAP (256 * 1024)

typedef struct {
    /* In-memory file buffer */
    uint8_t buf[MOCK_BUF_CAP];
    size_t len;
    size_t cursor;
    int next_fd;

    /* Call counters */
    int open_calls;
    int write_calls;
    int writev_calls;
    int pread_calls;
    int pwrite_calls;
    int fsync_calls;
    int fdatasync_calls;
    int fcntl_fullfsync_calls;
    int fcntl_barrier_calls;
    int ftruncate_calls;
    int fstat_calls;
    int close_calls;
    int flock_calls;
    int last_flock_op;
    int rename_calls;
    int unlink_calls;

    /* Recorded paths */
    char last_open_path[512];
    int last_open_flags;
    mode_t last_open_mode;
    int dir_open_calls;
    char dir_open_paths[4][512];
    char last_rename_src[512];
    char last_rename_dst[512];
    char last_unlink_path[512];

    /* Fault injection knobs */
    int open_eintr_rem;
    int open_eexist_rem;
    int open_fail_rdonly_errno; /* if non-zero, fail O_RDONLY open with this errno */
    int open_fail_rdwr_errno;   /* if non-zero, fail O_RDWR open with this errno */
    int open_fail_dir_errno;    /* if non-zero, fail O_DIRECTORY open with this errno */

    int write_eintr_rem;
    int write_fail_errno;
    bool write_return_zero;
    size_t write_max_chunk;     /* 0 = unlimited */

    int writev_eintr_rem;
    int writev_fail_errno;
    bool writev_return_zero;
    size_t writev_max_chunk;    /* 0 = unlimited */
    int writev_eintr_every;     /* if > 0, return EINTR every Nth call */

    int pread_eintr_rem;
    int pread_fail_errno;
    size_t pread_max_chunk;

    int pwrite_eintr_rem;
    int pwrite_fail_errno;
    bool pwrite_return_zero;
    size_t pwrite_max_chunk;

    int fsync_eintr_rem;
    int fsync_fail_errno;
    int fsync_fail_once_errno;  /* fails first fsync/fcntl call, then clears */

    int fdatasync_eintr_rem;
    int fdatasync_fail_errno;

    int fcntl_eintr_rem;
    int fcntl_fail_errno;
    int fcntl_fail_once_errno;

    int ftruncate_eintr_rem;
    int ftruncate_fail_errno;

    int fstat_eintr_rem;
    int fstat_fail_errno;

    int close_fail_errno;       /* fails next close, clobbers errno if clobber set */
    int close_clobber_errno;    /* if non-zero, sets errno even when close succeeds/fails during cleanup */
    int flock_eintr_rem;
    int flock_fail_errno;
    int unlink_clobber_errno;   /* simulates unlink failing and clobbering errno */
    int rename_fail_errno;
} mock_state_t;

static mock_state_t g_mock;

static void mock_reset(void) {
    memset(&g_mock, 0, sizeof(g_mock));
    g_mock.next_fd = 100;
}

static int mock_open(const char * path, int flags, ...) {
    mode_t mode = 0;
    if (flags & O_CREAT) {
        va_list ap;
        va_start(ap, flags);
        mode = (mode_t)va_arg(ap, int);
        va_end(ap);
    }
    g_mock.open_calls++;
    snprintf(g_mock.last_open_path, sizeof(g_mock.last_open_path), "%s", path);
    g_mock.last_open_flags = flags;
    g_mock.last_open_mode = mode;
    if (flags & O_DIRECTORY) {
        if (g_mock.dir_open_calls < 4) {
            snprintf(g_mock.dir_open_paths[g_mock.dir_open_calls], 512, "%s", path);
        }
        g_mock.dir_open_calls++;
    }

    if (g_mock.open_eintr_rem > 0) {
        g_mock.open_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if ((flags & O_DIRECTORY) && g_mock.open_fail_dir_errno != 0) {
        errno = g_mock.open_fail_dir_errno;
        return -1;
    }
    if ((flags & O_EXCL) && g_mock.open_eexist_rem > 0) {
        g_mock.open_eexist_rem--;
        errno = EEXIST;
        return -1;
    }
    int acc = flags & O_ACCMODE;
    if (acc == O_RDONLY && !(flags & O_DIRECTORY) && g_mock.open_fail_rdonly_errno != 0) {
        errno = g_mock.open_fail_rdonly_errno;
        return -1;
    }
    if (acc == O_RDWR && g_mock.open_fail_rdwr_errno != 0) {
        errno = g_mock.open_fail_rdwr_errno;
        return -1;
    }
    return g_mock.next_fd++;
}

static ssize_t mock_write(int fd, const void * buf, size_t count) {
    (void)fd;
    g_mock.write_calls++;
    if (g_mock.write_eintr_rem > 0) {
        g_mock.write_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.write_fail_errno != 0) {
        errno = g_mock.write_fail_errno;
        return -1;
    }
    if (g_mock.write_return_zero) {
        return 0;
    }
    size_t take = count;
    if (g_mock.write_max_chunk > 0 && take > g_mock.write_max_chunk) {
        take = g_mock.write_max_chunk;
    }
    if (g_mock.cursor + take > MOCK_BUF_CAP) {
        errno = ENOSPC;
        return -1;
    }
    memcpy(g_mock.buf + g_mock.cursor, buf, take);
    g_mock.cursor += take;
    if (g_mock.cursor > g_mock.len) {
        g_mock.len = g_mock.cursor;
    }
    return (ssize_t)take;
}

static ssize_t mock_writev(int fd, const struct iovec * iov, int iovcnt) {
    (void)fd;
    g_mock.writev_calls++;
    if (g_mock.writev_eintr_rem > 0) {
        g_mock.writev_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.writev_eintr_every > 0 && (g_mock.writev_calls % g_mock.writev_eintr_every) == 0) {
        errno = EINTR;
        return -1;
    }
    if (g_mock.writev_fail_errno != 0) {
        errno = g_mock.writev_fail_errno;
        return -1;
    }
    if (g_mock.writev_return_zero) {
        return 0;
    }

    size_t budget = g_mock.writev_max_chunk > 0 ? g_mock.writev_max_chunk : SIZE_MAX;
    size_t total = 0;
    for (int i = 0; i < iovcnt && budget > 0; i++) {
        size_t take = iov[i].iov_len;
        if (take > budget) {
            take = budget;
        }
        if (g_mock.cursor + take > MOCK_BUF_CAP) {
            errno = ENOSPC;
            return -1;
        }
        memcpy(g_mock.buf + g_mock.cursor, iov[i].iov_base, take);
        g_mock.cursor += take;
        if (g_mock.cursor > g_mock.len) {
            g_mock.len = g_mock.cursor;
        }
        total += take;
        budget -= take;
    }
    return (ssize_t)total;
}

static ssize_t mock_pread(int fd, void * buf, size_t count, off_t offset) {
    (void)fd;
    g_mock.pread_calls++;
    if (g_mock.pread_eintr_rem > 0) {
        g_mock.pread_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.pread_fail_errno != 0) {
        errno = g_mock.pread_fail_errno;
        return -1;
    }
    if (offset < 0 || (size_t)offset >= g_mock.len) {
        return 0;
    }
    size_t avail = g_mock.len - (size_t)offset;
    size_t take = count < avail ? count : avail;
    if (g_mock.pread_max_chunk > 0 && take > g_mock.pread_max_chunk) {
        take = g_mock.pread_max_chunk;
    }
    memcpy(buf, g_mock.buf + (size_t)offset, take);
    return (ssize_t)take;
}

static ssize_t mock_pwrite(int fd, const void * buf, size_t count, off_t offset) {
    (void)fd;
    g_mock.pwrite_calls++;
    if (g_mock.pwrite_eintr_rem > 0) {
        g_mock.pwrite_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.pwrite_fail_errno != 0) {
        errno = g_mock.pwrite_fail_errno;
        return -1;
    }
    if (g_mock.pwrite_return_zero) {
        return 0;
    }
    if (offset < 0) {
        errno = EINVAL;
        return -1;
    }
    size_t take = count;
    if (g_mock.pwrite_max_chunk > 0 && take > g_mock.pwrite_max_chunk) {
        take = g_mock.pwrite_max_chunk;
    }
    size_t off = (size_t)offset;
    if (off + take > MOCK_BUF_CAP) {
        errno = ENOSPC;
        return -1;
    }
    if (off > g_mock.len) {
        memset(g_mock.buf + g_mock.len, 0, off - g_mock.len);
    }
    memcpy(g_mock.buf + off, buf, take);
    if (off + take > g_mock.len) {
        g_mock.len = off + take;
    }
    return (ssize_t)take;
}

static int mock_fsync(int fd) {
    (void)fd;
    g_mock.fsync_calls++;
    if (g_mock.fsync_eintr_rem > 0) {
        g_mock.fsync_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.fsync_fail_once_errno != 0) {
        int e = g_mock.fsync_fail_once_errno;
        g_mock.fsync_fail_once_errno = 0;
        errno = e;
        return -1;
    }
    if (g_mock.fsync_fail_errno != 0) {
        errno = g_mock.fsync_fail_errno;
        return -1;
    }
    return 0;
}

#if !defined(__APPLE__)
static int mock_fdatasync(int fd) {
    (void)fd;
    g_mock.fdatasync_calls++;
    if (g_mock.fdatasync_eintr_rem > 0) {
        g_mock.fdatasync_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.fdatasync_fail_errno != 0) {
        errno = g_mock.fdatasync_fail_errno;
        return -1;
    }
    return 0;
}
#endif

#if defined(__APPLE__)
static int mock_fcntl(int fd, int cmd, ...) {
    (void)fd;
    if (cmd == F_FULLFSYNC) {
        g_mock.fcntl_fullfsync_calls++;
    }
#ifdef F_BARRIERFSYNC
    else if (cmd == F_BARRIERFSYNC) {
        g_mock.fcntl_barrier_calls++;
    }
#endif
    if (g_mock.fcntl_eintr_rem > 0) {
        g_mock.fcntl_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.fcntl_fail_once_errno != 0) {
        int e = g_mock.fcntl_fail_once_errno;
        g_mock.fcntl_fail_once_errno = 0;
        errno = e;
        return -1;
    }
    if (g_mock.fcntl_fail_errno != 0) {
        errno = g_mock.fcntl_fail_errno;
        return -1;
    }
    return 0;
}
#endif

static int mock_ftruncate(int fd, off_t length) {
    (void)fd;
    g_mock.ftruncate_calls++;
    if (g_mock.ftruncate_eintr_rem > 0) {
        g_mock.ftruncate_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.ftruncate_fail_errno != 0) {
        errno = g_mock.ftruncate_fail_errno;
        return -1;
    }
    if (length < 0 || (size_t)length > MOCK_BUF_CAP) {
        errno = EINVAL;
        return -1;
    }
    if ((size_t)length > g_mock.len) {
        memset(g_mock.buf + g_mock.len, 0, (size_t)length - g_mock.len);
    }
    g_mock.len = (size_t)length;
    return 0;
}

static int mock_fstat(int fd, struct stat * st) {
    (void)fd;
    g_mock.fstat_calls++;
    if (g_mock.fstat_eintr_rem > 0) {
        g_mock.fstat_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.fstat_fail_errno != 0) {
        errno = g_mock.fstat_fail_errno;
        return -1;
    }
    memset(st, 0, sizeof(*st));
    st->st_size = (off_t)g_mock.len;
    return 0;
}

static int mock_close(int fd) {
    (void)fd;
    g_mock.close_calls++;
    if (g_mock.close_fail_errno != 0) {
        int e = g_mock.close_fail_errno;
        g_mock.close_fail_errno = 0;
        errno = e;
        return -1;
    }
    if (g_mock.close_clobber_errno != 0) {
        errno = g_mock.close_clobber_errno;
        return -1;
    }
    return 0;
}

static int mock_flock(int fd, int op) {
    (void)fd;
    g_mock.flock_calls++;
    g_mock.last_flock_op = op;
    if (g_mock.flock_eintr_rem > 0) {
        g_mock.flock_eintr_rem--;
        errno = EINTR;
        return -1;
    }
    if (g_mock.flock_fail_errno != 0) {
        errno = g_mock.flock_fail_errno;
        return -1;
    }
    return 0;
}

static int mock_rename(const char * oldpath, const char * newpath) {
    g_mock.rename_calls++;
    snprintf(g_mock.last_rename_src, sizeof(g_mock.last_rename_src), "%s", oldpath);
    snprintf(g_mock.last_rename_dst, sizeof(g_mock.last_rename_dst), "%s", newpath);
    if (g_mock.rename_fail_errno != 0) {
        errno = g_mock.rename_fail_errno;
        return -1;
    }
    return 0;
}

static int mock_unlink(const char * path) {
    g_mock.unlink_calls++;
    snprintf(g_mock.last_unlink_path, sizeof(g_mock.last_unlink_path), "%s", path);
    if (g_mock.unlink_clobber_errno != 0) {
        errno = g_mock.unlink_clobber_errno;
        return -1;
    }
    return 0;
}

/* ------------------------------------------------------------------------- */
/* Include the REAL ../c/syncfs.c with mocked syscalls & static linkage      */
/* ------------------------------------------------------------------------- */

#define open mock_open
#define write mock_write
#define writev mock_writev
#define pread mock_pread
#define pwrite mock_pwrite
#define fsync mock_fsync
#if !defined(__APPLE__)
#define fdatasync mock_fdatasync
#endif
#if defined(__APPLE__)
#define fcntl mock_fcntl
#endif
#define ftruncate mock_ftruncate
#define fstat mock_fstat
#define close mock_close
#define flock mock_flock
#define rename mock_rename
#define unlink mock_unlink

#undef LEAN_EXPORT
#define LEAN_EXPORT static

#include "../c/syncfs.c"

#undef open
#undef write
#undef writev
#undef pread
#undef pwrite
#undef fsync
#if !defined(__APPLE__)
#undef fdatasync
#endif
#if defined(__APPLE__)
#undef fcntl
#endif
#undef ftruncate
#undef fstat
#undef close
#undef flock
#undef rename
#undef unlink

#undef LEAN_EXPORT
#if defined(_WIN32)
#define LEAN_EXPORT __declspec(dllexport)
#else
#define LEAN_EXPORT __attribute__((visibility("default")))
#endif

/* ------------------------------------------------------------------------- */
/* Fault-injection test cases                                                */
/* ------------------------------------------------------------------------- */

static char g_fail_msg[512];

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        snprintf(g_fail_msg, sizeof(g_fail_msg), "C fault test failed (%s:%d): %s", __FILE__, __LINE__, (msg)); \
        return false; \
    } \
} while (0)

static lean_obj_res mk_ba(const uint8_t * data, size_t len) {
    lean_obj_res ba = lean_alloc_sarray(1, len, len);
    if (len > 0) {
        memcpy(lean_sarray_cptr(ba), data, len);
    }
    return ba;
}

static bool expect_io_ok(lean_obj_res r) {
    bool ok = lean_io_result_is_ok(r);
    lean_dec(r);
    return ok;
}

static bool expect_io_err(lean_obj_res r) {
    bool err = lean_io_result_is_error(r);
    lean_dec(r);
    return err;
}

/* Extract errno code from IO.Error or check via tag/message:
 * We compare against lean_decode_io_error(expected_errno, ...) ctor tag! */
static bool expect_io_errno_tag(lean_obj_res r, int expected_errno, b_lean_obj_arg fname) {
    if (!lean_io_result_is_error(r)) {
        lean_dec(r);
        return false;
    }
    b_lean_obj_res err_obj = lean_io_result_get_error(r);
    unsigned actual_tag = lean_obj_tag(err_obj);
    lean_obj_res ref_err = lean_decode_io_error(expected_errno, fname);
    unsigned expected_tag = lean_obj_tag(ref_err);
    lean_dec(ref_err);
    lean_dec(r);
    return actual_tag == expected_tag;
}

/* 1. EINTR retries + partial write + zero-return write -> EIO */
static bool test_eintr_and_partial_write(void) {
    mock_reset();
    g_mock.open_eintr_rem = 3;
    g_mock.write_eintr_rem = 2;
    g_mock.write_max_chunk = 3;

    lean_obj_res path = lean_mk_string("/mock/wal.log");
    lean_obj_res r_open = syncfs_open_append(path, 0644);
    CHECK(lean_io_result_is_ok(r_open), "openAppend should retry EINTR");
    CHECK(g_mock.open_calls == 4, "openAppend expected 4 open calls (3 EINTR + 1 ok)");
    CHECK((g_mock.last_open_flags & O_CLOEXEC) != 0, "open must pass O_CLOEXEC");

    lean_obj_res fh = lean_io_result_take_value(r_open);

    const uint8_t payload[] = "0123456789abcdefghij";
    size_t plen = sizeof(payload) - 1;
    lean_obj_res ba = mk_ba(payload, plen);
    CHECK(expect_io_ok(syncfs_write_all(fh, ba)), "writeAll should handle EINTR + partial writes");
    CHECK(g_mock.len == plen && memcmp(g_mock.buf, payload, plen) == 0, "partial writeAll byte mismatch");
    CHECK(g_mock.write_calls == 2 + 7, "expected 2 EINTR + 7 partial write calls");

    /* Zero-return write must fail with EIO (not infinite loop) */
    g_mock.write_return_zero = true;
    CHECK(expect_io_errno_tag(syncfs_write_all(fh, ba), EIO, NULL), "write returning 0 must yield EIO");

    /* pwriteAll on O_APPEND handle MUST fail with EINVAL (prevents Linux/macOS divergence) */
    g_mock.write_return_zero = false;
    CHECK(expect_io_errno_tag(syncfs_pwrite_all(fh, 0, ba), EINVAL, NULL),
          "pwriteAll on openAppend must fail with EINVAL");
    CHECK(g_mock.pwrite_calls == 0, "rejected pwriteAll on O_APPEND must not invoke pwrite(2)");

    /* openReadWriteAppend: sets O_RDWR|O_APPEND|O_CREAT|O_CLOEXEC and rejects pwriteAll */
    lean_obj_res r_rwa = syncfs_open_read_write_append(path, 0600);
    CHECK(lean_io_result_is_ok(r_rwa), "openReadWriteAppend failed");
    CHECK((g_mock.last_open_flags & (O_RDWR | O_APPEND | O_CREAT | O_CLOEXEC)) ==
          (O_RDWR | O_APPEND | O_CREAT | O_CLOEXEC), "openReadWriteAppend flags mismatch");
    lean_obj_res fh_rwa = lean_io_result_take_value(r_rwa);
    CHECK(expect_io_errno_tag(syncfs_pwrite_all(fh_rwa, 0, ba), EINVAL, NULL),
          "pwriteAll on openReadWriteAppend must fail with EINVAL");
    CHECK(expect_io_ok(syncfs_close(fh_rwa)), "close rwa failed");
    lean_dec(fh_rwa);

    /* openReadOnly: sets O_RDONLY|O_CLOEXEC without O_CREAT */
    lean_obj_res r_ro = syncfs_open_read_only(path);
    CHECK(lean_io_result_is_ok(r_ro), "openReadOnly failed");
    CHECK((g_mock.last_open_flags & O_ACCMODE) == O_RDONLY &&
          (g_mock.last_open_flags & O_CREAT) == 0 &&
          (g_mock.last_open_flags & O_CLOEXEC) != 0, "openReadOnly flags mismatch");
    lean_obj_res fh_ro = lean_io_result_take_value(r_ro);
    CHECK(expect_io_ok(syncfs_close(fh_ro)), "close ro failed");
    lean_dec(fh_ro);

    lean_dec(ba);
    CHECK(expect_io_ok(syncfs_close(fh)), "close should succeed");
    lean_dec(fh);
    lean_dec(path);
    return true;
}

/* 2. Partial writev across mid-iovec, iovec boundaries, >64 batch boundary, and EINTR */
static bool test_partial_writev_and_eintr(void) {
    mock_reset();
    g_mock.writev_max_chunk = 7; /* splits mid-iovec and across iovecs */
    g_mock.writev_eintr_every = 5;

    lean_obj_res path = lean_mk_string("/mock/vec.wal");
    lean_obj_res r_open = syncfs_open_create_trunc(path, 0644);
    CHECK(lean_io_result_is_ok(r_open), "openCreateTrunc failed");
    lean_obj_res fh = lean_io_result_take_value(r_open);

    /* Build 150 chunks (> 2x SYNCFS_IOV_BATCH) with empty chunks interleaved */
    size_t num_chunks = 150;
    lean_obj_res arr = lean_alloc_array(num_chunks, num_chunks);
    uint8_t expected[4096];
    size_t exp_len = 0;

    for (size_t i = 0; i < num_chunks; i++) {
        if (i % 11 == 0) {
            lean_array_set_core(arr, i, mk_ba(NULL, 0));
        } else {
            char tmp[32];
            int n = snprintf(tmp, sizeof(tmp), "c%03zu:", i);
            lean_array_set_core(arr, i, mk_ba((const uint8_t *)tmp, (size_t)n));
            memcpy(expected + exp_len, tmp, (size_t)n);
            exp_len += (size_t)n;
        }
    }

    CHECK(expect_io_ok(syncfs_writev_all(fh, arr)), "writevAll partial+EINTR failed");
    CHECK(g_mock.len == exp_len, "writevAll byte count mismatch");
    CHECK(memcmp(g_mock.buf, expected, exp_len) == 0, "writevAll byte content mismatch");
    CHECK(g_mock.writev_calls > 100, "expected many partial writev calls");

    /* Zero-return writev must yield EIO */
    g_mock.writev_eintr_every = 0;
    g_mock.writev_return_zero = true;
    CHECK(expect_io_errno_tag(syncfs_writev_all(fh, arr), EIO, NULL), "writev returning 0 must yield EIO");

    lean_dec(arr);
    CHECK(expect_io_ok(syncfs_close(fh)), "close failed");
    lean_dec(fh);
    lean_dec(path);
    return true;
}

/* 3. Partial pread/pwrite + EINTR on pread/pwrite/fstat/ftruncate */
static bool test_positioned_and_metadata_eintr(void) {
    mock_reset();
    lean_obj_res path = lean_mk_string("/mock/pos.dat");
    lean_obj_res r_open = syncfs_open_read_write(path, 0644);
    CHECK(lean_io_result_is_ok(r_open), "openReadWrite failed");
    lean_obj_res fh = lean_io_result_take_value(r_open);

    g_mock.pwrite_eintr_rem = 2;
    g_mock.pwrite_max_chunk = 4;
    const uint8_t msg[] = "abcdefghijklmnop";
    lean_obj_res ba = mk_ba(msg, 16);
    CHECK(expect_io_ok(syncfs_pwrite_all(fh, 2, ba)), "pwriteAll partial+EINTR failed");
    CHECK(g_mock.len == 18 && g_mock.buf[0] == 0 && g_mock.buf[1] == 0 &&
          memcmp(g_mock.buf + 2, msg, 16) == 0, "pwriteAll content mismatch");
    CHECK(g_mock.pwrite_calls == 2 + 4, "expected 2 EINTR + 4 partial pwrite calls");

    /* Zero-return pwrite -> EIO */
    g_mock.pwrite_return_zero = true;
    CHECK(expect_io_errno_tag(syncfs_pwrite_all(fh, 0, ba), EIO, NULL), "pwrite 0 must yield EIO");
    g_mock.pwrite_return_zero = false;

    /* Partial pread + EINTR + EOF */
    g_mock.pread_eintr_rem = 2;
    g_mock.pread_max_chunk = 5;
    lean_obj_res r_read = syncfs_pread(fh, 2, 100);
    CHECK(lean_io_result_is_ok(r_read), "pread partial+EINTR failed");
    lean_obj_res out_ba = lean_io_result_take_value(r_read);
    CHECK(lean_sarray_size(out_ba) == 16 && memcmp(lean_sarray_cptr(out_ba), msg, 16) == 0,
          "pread partial content mismatch");
    lean_dec(out_ba);

    /* fstat + ftruncate EINTR */
    g_mock.fstat_eintr_rem = 2;
    lean_obj_res r_sz = syncfs_size(fh);
    CHECK(lean_io_result_is_ok(r_sz), "size EINTR failed");
    lean_obj_res sz_box = lean_io_result_take_value(r_sz);
    CHECK(lean_unbox_uint64(sz_box) == 18, "size mismatch");
    lean_dec(sz_box);
    CHECK(g_mock.fstat_calls == 3, "expected 3 fstat calls");

    g_mock.ftruncate_eintr_rem = 2;
    CHECK(expect_io_ok(syncfs_truncate(fh, 6)), "truncate EINTR failed");
    CHECK(g_mock.ftruncate_calls == 3 && g_mock.len == 6, "truncate did not retry/apply");

    lean_dec(ba);
    CHECK(expect_io_ok(syncfs_close(fh)), "close failed");
    lean_dec(fh);
    lean_dec(path);
    return true;
}

/* 4. close(2) must NEVER retry on EINTR or EIO, must surface error, and remain idempotent */
static bool test_close_no_retry_and_error_surface(void) {
    /* Case A: close fails with EINTR -> no retry, fd marked closed, second close ok */
    mock_reset();
    lean_obj_res path = lean_mk_string("/mock/close.dat");
    lean_obj_res fh1 = lean_io_result_take_value(syncfs_open_append(path, 0644));
    g_mock.close_fail_errno = EINTR;
    CHECK(expect_io_errno_tag(syncfs_close(fh1), EINTR, NULL), "close EINTR must be surfaced");
    CHECK(g_mock.close_calls == 1, "close(2) MUST NOT be retried on EINTR");
    CHECK(expect_io_ok(syncfs_close(fh1)), "second close after failed close must be idempotent");
    CHECK(g_mock.close_calls == 1, "second close must not call close(2) again");
    lean_dec(fh1);
    CHECK(g_mock.close_calls == 1, "finalizer must not call close(2) on already-closed fd");

    /* Case B: close fails with delayed writeback EIO -> surfaced cleanly, no retry */
    mock_reset();
    lean_obj_res fh2 = lean_io_result_take_value(syncfs_open_append(path, 0644));
    g_mock.close_fail_errno = EIO;
    CHECK(expect_io_errno_tag(syncfs_close(fh2), EIO, NULL), "close EIO must be surfaced");
    CHECK(g_mock.close_calls == 1, "close(2) MUST NOT be retried on EIO");
    lean_dec(fh2);
    lean_dec(path);
    return true;
}

/* 5. Platform sync barriers (macOS F_FULLFSYNC/F_BARRIERFSYNC fallback vs Linux fdatasync/fsync) */
static bool test_platform_sync_barriers(void) {
    mock_reset();
    lean_obj_res path = lean_mk_string("/mock/sync.wal");
    lean_obj_res fh = lean_io_result_take_value(syncfs_open_append(path, 0644));

#if defined(__APPLE__)
    /* F_FULLFSYNC retries EINTR */
    g_mock.fcntl_eintr_rem = 2;
    CHECK(expect_io_ok(syncfs_sync_data(fh, SYNCFS_MODE_FULL)), "F_FULLFSYNC EINTR failed");
    CHECK(g_mock.fcntl_fullfsync_calls == 3 && g_mock.fsync_calls == 0,
          "expected 3 F_FULLFSYNC calls and 0 fsync fallback");

    /* Fallback to fsync ONLY on ENOTSUP, EINVAL, ENOTTY */
    int fallback_errs[3] = { ENOTSUP, EINVAL, ENOTTY };
    for (int i = 0; i < 3; i++) {
        g_mock.fcntl_fullfsync_calls = 0;
        g_mock.fsync_calls = 0;
        g_mock.fcntl_fail_errno = fallback_errs[i];
        g_mock.fsync_eintr_rem = 1;
        CHECK(expect_io_ok(syncfs_sync_all(fh, SYNCFS_MODE_FULL)), "F_FULLFSYNC fallback failed");
        CHECK(g_mock.fcntl_fullfsync_calls == 1 && g_mock.fsync_calls == 2,
              "expected 1 F_FULLFSYNC + 2 fsync (1 EINTR + 1 ok)");
    }

    /* Non-fallback error (EIO) must NOT fall back to fsync */
    g_mock.fcntl_fullfsync_calls = 0;
    g_mock.fsync_calls = 0;
    g_mock.fcntl_fail_errno = EIO;
    CHECK(expect_io_errno_tag(syncfs_sync_data(fh, SYNCFS_MODE_FULL), EIO, NULL),
          "F_FULLFSYNC EIO must not fall back");
    CHECK(g_mock.fcntl_fullfsync_calls == 1 && g_mock.fsync_calls == 0,
          "EIO must not trigger fsync fallback");

    /* F_BARRIERFSYNC fallback on ENOTSUP */
#ifdef F_BARRIERFSYNC
    g_mock.fcntl_barrier_calls = 0;
    g_mock.fsync_calls = 0;
    g_mock.fcntl_fail_errno = ENOTSUP;
    CHECK(expect_io_ok(syncfs_sync_data(fh, SYNCFS_MODE_BARRIER)), "F_BARRIERFSYNC fallback failed");
    CHECK(g_mock.fcntl_barrier_calls == 1 && g_mock.fsync_calls == 1,
          "expected F_BARRIERFSYNC -> fsync fallback");
#endif
    g_mock.fcntl_fail_errno = 0;
#else
    /* Linux: syncData uses fdatasync, syncAll uses fsync, both retry EINTR */
    g_mock.fdatasync_eintr_rem = 2;
    CHECK(expect_io_ok(syncfs_sync_data(fh, SYNCFS_MODE_FULL)), "fdatasync EINTR failed");
    CHECK(g_mock.fdatasync_calls == 3 && g_mock.fsync_calls == 0,
          "Linux syncData must use fdatasync");

    g_mock.fsync_eintr_rem = 2;
    CHECK(expect_io_ok(syncfs_sync_all(fh, SYNCFS_MODE_FULL)), "fsync EINTR failed");
    CHECK(g_mock.fsync_calls == 3, "Linux syncAll must use fsync");
#endif

    /* SyncMode.none must perform zero sync syscalls */
    int prev_fsync = g_mock.fsync_calls;
    int prev_fdata = g_mock.fdatasync_calls;
    int prev_full = g_mock.fcntl_fullfsync_calls;
    CHECK(expect_io_ok(syncfs_sync_data(fh, SYNCFS_MODE_NONE)), "mode none failed");
    CHECK(expect_io_ok(syncfs_sync_all(fh, SYNCFS_MODE_NONE)), "mode none failed");
    CHECK(g_mock.fsync_calls == prev_fsync && g_mock.fdatasync_calls == prev_fdata &&
          g_mock.fcntl_fullfsync_calls == prev_full, "SyncMode.none must be a no-op");

    /* Invalid mode -> EINVAL */
    CHECK(expect_io_errno_tag(syncfs_sync_data(fh, 99), EINVAL, NULL), "invalid mode must return EINVAL");

    /* writeAllAndSync & writevAllAndSync hot paths */
    lean_obj_res ba = mk_ba((const uint8_t *)"wal", 3);
    CHECK(expect_io_ok(syncfs_write_all_and_sync(fh, ba, SYNCFS_MODE_FULL)), "writeAllAndSync failed");
    lean_obj_res arr = lean_alloc_array(1, 1);
    lean_inc(ba);
    lean_array_set_core(arr, 0, ba);
    CHECK(expect_io_ok(syncfs_writev_all_and_sync(fh, arr, SYNCFS_MODE_FULL)), "writevAllAndSync failed");
    lean_dec(arr);
    lean_dec(ba);

    CHECK(expect_io_ok(syncfs_close(fh)), "close failed");
    lean_dec(fh);
    lean_dec(path);
    return true;
}

/* 6. syncFile fallback (O_RDONLY EACCES -> O_RDWR -> O_WRONLY, and fsync EBADF -> O_RDWR) */
static bool test_sync_file_fallbacks(void) {
    lean_obj_res path = lean_mk_string("/mock/wo.bin");

    /* Case A: O_RDONLY EACCES, O_RDWR EACCES -> falls back to O_WRONLY */
    mock_reset();
    g_mock.open_fail_rdonly_errno = EACCES;
    g_mock.open_fail_rdwr_errno = EACCES;
    CHECK(expect_io_ok(syncfs_sync_file(path, SYNCFS_MODE_FULL)), "syncFile O_WRONLY fallback failed");
    CHECK(g_mock.open_calls == 3 && (g_mock.last_open_flags & O_ACCMODE) == O_WRONLY,
          "expected O_RDONLY -> O_RDWR -> O_WRONLY fallback");

    /* Case B: O_RDONLY opens, first sync fails with EBADF -> reopens O_RDWR and retries */
    mock_reset();
#if defined(__APPLE__)
    g_mock.fcntl_fail_once_errno = EBADF;
#else
    g_mock.fsync_fail_once_errno = EBADF;
#endif
    CHECK(expect_io_ok(syncfs_sync_file(path, SYNCFS_MODE_FULL)), "syncFile EBADF reopen O_RDWR failed");
    CHECK(g_mock.open_calls == 2 && (g_mock.last_open_flags & O_ACCMODE) == O_RDWR,
          "expected reopen O_RDWR after EBADF on O_RDONLY");

    lean_dec(path);
    return true;
}

/* 7. atomicWriteFile / atomicWriteFilev: EEXIST retries, errno preservation, cleanup invariants */
static bool test_atomic_write_faults_and_cleanup(void) {
    lean_obj_res path = lean_mk_string("/mock/dir/target.bin");
    lean_obj_res ba = mk_ba((const uint8_t *)"atomic-data", 11);

    /* Case A: 5 EEXIST collisions on temp creation -> retries and succeeds with explicit file_mode */
    mock_reset();
    g_mock.open_eexist_rem = 5;
    CHECK(expect_io_ok(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0600)),
          "atomicWriteFile should retry EEXIST");
    /* 5 EEXIST + 1 temp open + 1 syncDir open = 7 */
    CHECK(g_mock.open_calls == 7 && g_mock.rename_calls == 1 && g_mock.unlink_calls == 0,
          "unexpected call counts after EEXIST retry");

    /* Case B: write fails with ENOSPC, cleanup close & unlink clobber errno -> ENOSPC preserved */
    mock_reset();
    g_mock.write_fail_errno = ENOSPC;
    g_mock.close_clobber_errno = EPERM;
    g_mock.unlink_clobber_errno = EACCES;
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0644), ENOSPC, path),
          "write ENOSPC must be preserved across cleanup");
    CHECK(g_mock.close_calls == 1 && g_mock.unlink_calls == 1 && g_mock.rename_calls == 0,
          "write failure must close and unlink temp without renaming");
    CHECK(g_mock.last_open_mode == 0644, "temp file mode 0644 mismatch");

    /* Case B2: explicit 0600 mode reaches open(2) */
    mock_reset();
    g_mock.write_fail_errno = ENOSPC;
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0600), ENOSPC, path),
          "write ENOSPC with 0600 failed");
    CHECK(g_mock.last_open_mode == 0600, "temp file mode 0600 must be passed to open(2)");

    /* Case B3: trailing slash target rejected immediately with EISDIR (0 opens, 0 writes) */
    mock_reset();
    lean_obj_res slash_path = lean_mk_string("/mock/dir/");
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(slash_path, ba, SYNCFS_MODE_FULL, 0644), EISDIR, slash_path),
          "trailing slash target must fail immediately with EISDIR");
    CHECK(g_mock.open_calls == 0 && g_mock.write_calls == 0 && g_mock.unlink_calls == 0,
          "trailing slash rejection must perform zero syscalls");
    lean_dec(slash_path);

    /* Case C: syncAll fails with EIO -> close + unlink + EIO preserved */
    mock_reset();
#if defined(__APPLE__)
    g_mock.fcntl_fail_errno = EIO;
#else
    g_mock.fsync_fail_errno = EIO;
#endif
    g_mock.unlink_clobber_errno = EPERM;
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0644), EIO, path),
          "syncAll EIO must be preserved");
    CHECK(g_mock.close_calls == 1 && g_mock.unlink_calls == 1 && g_mock.rename_calls == 0,
          "syncAll failure must close and unlink temp");

    /* Case D: close fails with EIO -> NO close retry, unlink called, EIO preserved */
    mock_reset();
    g_mock.close_fail_errno = EIO;
    g_mock.unlink_clobber_errno = EPERM;
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0644), EIO, path),
          "close EIO must be preserved");
    CHECK(g_mock.close_calls == 1 && g_mock.unlink_calls == 1 && g_mock.rename_calls == 0,
          "close failure must not retry close, must unlink temp");

    /* Case E: rename fails with EXDEV -> unlink called, EXDEV preserved, close NOT called twice */
    mock_reset();
    g_mock.rename_fail_errno = EXDEV;
    g_mock.unlink_clobber_errno = EPERM;
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0644), EXDEV, path),
          "rename EXDEV must be preserved");
    CHECK(g_mock.close_calls == 1 && g_mock.rename_calls == 1 && g_mock.unlink_calls == 1,
          "rename failure must unlink temp without double-closing fd");

    /* Case F: syncDir fails AFTER rename succeeded -> MUST NOT unlink tmp_path! */
    mock_reset();
    g_mock.open_fail_dir_errno = EIO;
    CHECK(expect_io_errno_tag(syncfs_atomic_write_file(path, ba, SYNCFS_MODE_FULL, 0644), EIO, path),
          "post-rename syncDir EIO must be returned");
    CHECK(g_mock.rename_calls == 1 && g_mock.unlink_calls == 0,
          "post-rename syncDir failure MUST NOT unlink tmp_path");

    /* Case G: atomicWriteFilev partial writev + syncDir + atomicRename */
    mock_reset();
    g_mock.writev_max_chunk = 3;
    lean_obj_res arr = lean_alloc_array(2, 2);
    lean_array_set_core(arr, 0, mk_ba((const uint8_t *)"hello-", 6));
    lean_array_set_core(arr, 1, mk_ba((const uint8_t *)"world", 5));
    CHECK(expect_io_ok(syncfs_atomic_write_filev(path, arr, SYNCFS_MODE_FULL, 0600)),
          "atomicWriteFilev mock failed");
    CHECK(g_mock.len == 11 && memcmp(g_mock.buf, "hello-world", 11) == 0,
          "atomicWriteFilev byte mismatch");
    lean_dec(arr);

    /* Case H: same-dir vs cross-dir atomicRename & syncDir empty/bare paths */
    mock_reset();
    lean_obj_res src = lean_mk_string("bare_src");
    lean_obj_res dst = lean_mk_string("bare_dst");
    CHECK(expect_io_ok(syncfs_atomic_rename(src, dst, SYNCFS_MODE_FULL)), "atomicRename bare failed");
    CHECK(g_mock.dir_open_calls == 1 && strcmp(g_mock.dir_open_paths[0], ".") == 0,
          "same-dir bare rename must sync '.' once");

    /* Cross-directory rename MUST sync both parent_dst and parent_src */
    mock_reset();
    lean_obj_res csrc = lean_mk_string("/dirA/src.bin");
    lean_obj_res cdst = lean_mk_string("/dirB/dst.bin");
    CHECK(expect_io_ok(syncfs_atomic_rename(csrc, cdst, SYNCFS_MODE_FULL)), "cross-dir atomicRename failed");
    CHECK(g_mock.dir_open_calls == 2 &&
          strcmp(g_mock.dir_open_paths[0], "/dirB") == 0 &&
          strcmp(g_mock.dir_open_paths[1], "/dirA") == 0,
          "cross-dir atomicRename must sync both dst parent and src parent");
    lean_dec(csrc);
    lean_dec(cdst);

    lean_obj_res empty_dir = lean_mk_string("");
    CHECK(expect_io_ok(syncfs_sync_dir(empty_dir, SYNCFS_MODE_FULL)), "syncDir empty failed");
    CHECK(strcmp(g_mock.last_open_path, ".") == 0, "empty dir must sync '.'");

    /* Parent dir helper edge cases */
    char * p1 = syncfs_parent_dir_dup("file.txt");
    char * p2 = syncfs_parent_dir_dup("/root.txt");
    char * p3 = syncfs_parent_dir_dup("/a/b/c.txt");
    CHECK(p1 && strcmp(p1, ".") == 0, "parent of file.txt");
    CHECK(p2 && strcmp(p2, "/") == 0, "parent of /root.txt");
    CHECK(p3 && strcmp(p3, "/a/b") == 0, "parent of /a/b/c.txt");
    free(p1);
    free(p2);
    free(p3);

    /* Empty path to atomicWriteFile -> ENOENT */
    CHECK(expect_io_err(syncfs_atomic_write_file(empty_dir, ba, SYNCFS_MODE_FULL, 0644)),
          "empty target path must fail");

    lean_dec(empty_dir);
    lean_dec(src);
    lean_dec(dst);
    lean_dec(ba);
    lean_dec(path);
    return true;
}

/* 8. flock: EINTR retry, EWOULDBLOCK/EAGAIN -> false, EIO -> error, flags */
static bool test_flock_faults(void) {
    mock_reset();
    lean_obj_res path = lean_mk_string("/mock/LOCK");
    lean_obj_res fh = lean_io_result_take_value(syncfs_open_read_write(path, 0644));

    /* Blocking lock retries EINTR and passes LOCK_EX / LOCK_SH */
    g_mock.flock_eintr_rem = 2;
    CHECK(expect_io_ok(syncfs_lock(fh, 1)), "lock(exclusive) EINTR retry failed");
    CHECK(g_mock.flock_calls == 3 && g_mock.last_flock_op == LOCK_EX, "expected 3 calls with LOCK_EX");

    CHECK(expect_io_ok(syncfs_lock(fh, 0)), "lock(shared) failed");
    CHECK(g_mock.last_flock_op == LOCK_SH, "expected LOCK_SH");

    /* tryLock succeeds -> Bool.true (unboxed 1) */
    g_mock.flock_eintr_rem = 1;
    lean_obj_res r_ok = syncfs_try_lock(fh, 1);
    CHECK(lean_io_result_is_ok(r_ok), "tryLock ok failed");
    CHECK(lean_unbox(lean_io_result_get_value(r_ok)) == 1, "tryLock should return true");
    CHECK(g_mock.last_flock_op == (LOCK_EX | LOCK_NB), "expected LOCK_EX|LOCK_NB");
    lean_dec(r_ok);

    /* tryLock contention (EWOULDBLOCK) -> Bool.false (unboxed 0), NOT an error */
    g_mock.flock_fail_errno = EWOULDBLOCK;
    lean_obj_res r_busy = syncfs_try_lock(fh, 1);
    CHECK(lean_io_result_is_ok(r_busy), "tryLock EWOULDBLOCK must return ok false");
    CHECK(lean_unbox(lean_io_result_get_value(r_busy)) == 0, "tryLock EWOULDBLOCK must return false");
    lean_dec(r_busy);

    /* tryLock real error (EIO) -> IO.Error */
    g_mock.flock_fail_errno = EIO;
    CHECK(expect_io_errno_tag(syncfs_try_lock(fh, 1), EIO, NULL), "tryLock EIO must throw");
    g_mock.flock_fail_errno = 0;

    /* unlock retries EINTR and passes LOCK_UN */
    g_mock.flock_eintr_rem = 1;
    CHECK(expect_io_ok(syncfs_unlock(fh)), "unlock EINTR retry failed");
    CHECK(g_mock.last_flock_op == LOCK_UN, "expected LOCK_UN");

    /* Closed handle returns EBADF */
    CHECK(expect_io_ok(syncfs_close(fh)), "close failed");
    CHECK(expect_io_errno_tag(syncfs_lock(fh, 1), EBADF, NULL), "lock after close must return EBADF");
    CHECK(expect_io_errno_tag(syncfs_try_lock(fh, 1), EBADF, NULL), "tryLock after close must return EBADF");
    CHECK(expect_io_errno_tag(syncfs_unlock(fh), EBADF, NULL), "unlock after close must return EBADF");

    lean_dec(fh);
    lean_dec(path);
    return true;
}

LEAN_EXPORT lean_obj_res syncfs_run_c_fault_tests(void) {
    if (!test_eintr_and_partial_write() ||
        !test_partial_writev_and_eintr() ||
        !test_positioned_and_metadata_eintr() ||
        !test_close_no_retry_and_error_surface() ||
        !test_platform_sync_barriers() ||
        !test_sync_file_fallbacks() ||
        !test_atomic_write_faults_and_cleanup() ||
        !test_flock_faults()) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(g_fail_msg)));
    }
    return lean_io_result_mk_ok(lean_box(0));
}
