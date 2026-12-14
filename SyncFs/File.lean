module

public import SyncFs.Types

public section

namespace SyncFs

namespace SyncFile

/--
Open (creating if absent) in `O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC` mode.

The `mode` permission bits default to `0o644` (subject to the process `umask`).
If the file is newly created and the directory entry itself must survive a crash,
call `SyncFs.syncDir` on its parent directory once after creation.
Note: `pread` fails with `EBADF` on write-only handles (use `openReadWriteAppend` if you
need to replay with `pread` and then append), and `pwriteAll` fails with `EINVAL` on
`O_APPEND` handles to prevent Linux/macOS divergence.
-/
@[extern "syncfs_open_append"]
opaque openAppend (path : @& System.FilePath) (mode : UInt32 := 0o644) : IO SyncFile

/--
Open (creating if absent) in `O_RDWR | O_APPEND | O_CREAT | O_CLOEXEC` mode.

Ideal for WAL recovery-then-append workflows: supports `pread`, `size`, and `truncate`
for replay/recovery while guaranteeing `writeAll` / `writevAll` / `writeAllAndSync` /
`writevAllAndSync` always append to EOF (never overwriting offset 0).
`pwriteAll` is rejected with `EINVAL` on `O_APPEND` handles to prevent Linux/macOS
divergence. If newly created, call `SyncFs.syncDir` once on the parent directory.
-/
@[extern "syncfs_open_read_write_append"]
opaque openReadWriteAppend (path : @& System.FilePath) (mode : UInt32 := 0o644) : IO SyncFile

/--
Open (creating or truncating) in `O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC` mode.

The `mode` permission bits default to `0o644` (subject to the process `umask`).
-/
@[extern "syncfs_open_create_trunc"]
opaque openCreateTrunc (path : @& System.FilePath) (mode : UInt32 := 0o644) : IO SyncFile

/--
Open (creating if absent, without truncating) in `O_RDWR | O_CREAT | O_CLOEXEC` mode,
with the initial file cursor at offset `0`.

The `mode` permission bits default to `0o644` (subject to the process `umask`).
Use `pread`/`pwriteAll` for positioned I/O, or `openReadWriteAppend` if you intend to
append to an existing file with `writeAll`/`writevAll` without overwriting offset `0`.
-/
@[extern "syncfs_open_read_write"]
opaque openReadWrite (path : @& System.FilePath) (mode : UInt32 := 0o644) : IO SyncFile

/--
Open an existing file in `O_RDONLY | O_CLOEXEC` mode (does **not** create the file if absent).

Supports `pread`, `size`, `syncData`, `syncAll`, and `close`. Write operations fail with `EBADF`.
-/
@[extern "syncfs_open_read_only"]
opaque openReadOnly (path : @& System.FilePath) : IO SyncFile

/--
Write all bytes from `data` to `f`, retrying `EINTR` and partial `write(2)` calls
until every byte has been written. `data` is borrowed (`@&`) with zero copying.
-/
@[extern "syncfs_write_all"]
opaque writeAll (f : @& SyncFile) (data : @& ByteArray) : IO Unit

/--
Write all byte chunks via vectored `writev(2)` without concatenating `ByteArray`s.

Handles empty arrays, empty chunks, partial `writev(2)` returns, `EINTR`, and chunk
counts exceeding `IOV_MAX`. `chunks` is borrowed (`@&`) with zero copying.
-/
@[extern "syncfs_writev_all"]
opaque writevAll (f : @& SyncFile) (chunks : @& Array ByteArray) : IO Unit

/--
Flush file data (and size metadata required to retrieve it) to durable storage.

Uses `fdatasync(2)` on Linux and `F_FULLFSYNC` (with `fsync(2)` fallback on
`ENOTSUP`/`EINVAL`/`ENOTTY`) on macOS when `mode` is `.full` (default).
-/
@[extern "syncfs_sync_data"]
opaque syncData (f : @& SyncFile) (mode : SyncMode := .full) : IO Unit

/--
Flush file data and all metadata to durable storage.

Uses `fsync(2)` on Linux and `F_FULLFSYNC` (with `fsync(2)` fallback on
`ENOTSUP`/`EINVAL`/`ENOTTY`) on macOS when `mode` is `.full` (default).
-/
@[extern "syncfs_sync_all"]
opaque syncAll (f : @& SyncFile) (mode : SyncMode := .full) : IO Unit

/--
Write all bytes from `data` and flush data to durable storage (WAL commit hot path).
Equivalent to `writeAll` followed by `syncData`, executed in a single FFI call.
-/
@[extern "syncfs_write_all_and_sync"]
opaque writeAllAndSync (f : @& SyncFile) (data : @& ByteArray) (mode : SyncMode := .full) : IO Unit

/--
Write all byte chunks via `writev(2)` and flush data to durable storage
(batched WAL commit hot path). Equivalent to `writevAll` followed by `syncData`,
executed in a single FFI call without concatenating `ByteArray`s.
-/
@[extern "syncfs_writev_all_and_sync"]
opaque writevAllAndSync (f : @& SyncFile) (chunks : @& Array ByteArray) (mode : SyncMode := .full) : IO Unit

/--
Read up to `len` bytes starting at `offset` via `pread(2)` without modifying the
file offset. Returns fewer than `len` bytes only when EOF is reached.
-/
@[extern "syncfs_pread"]
opaque pread (f : @& SyncFile) (offset : UInt64) (len : USize) : IO ByteArray

/--
Write all bytes from `data` starting at `offset` via `pwrite(2)` without modifying
the file offset, retrying `EINTR` and partial writes. `data` is borrowed (`@&`).

Fails with `EINVAL` on handles opened with `O_APPEND` (`openAppend` / `openReadWriteAppend`)
to prevent silent divergence between Linux (where `pwrite(2)` ignores `offset` on `O_APPEND`)
and macOS (where `pwrite(2)` honors `offset`).
-/
@[extern "syncfs_pwrite_all"]
opaque pwriteAll (f : @& SyncFile) (offset : UInt64) (data : @& ByteArray) : IO Unit

/--
Return the current byte size of the file via `fstat(2)`.
-/
@[extern "syncfs_size"]
opaque size (f : @& SyncFile) : IO UInt64

/--
Truncate or extend the file to `len` bytes via `ftruncate(2)`.
-/
@[extern "syncfs_truncate"]
opaque truncate (f : @& SyncFile) (len : UInt64) : IO Unit

/--
Explicitly close the underlying POSIX file descriptor.

Closing an already-closed `SyncFile` is an idempotent no-op. Any other operation on a
closed `SyncFile` returns a clean `IO.Error` (`EBADF`). Does not retry `close(2)` on
`EINTR`, and surfaces delayed writeback errors (e.g. `EIO`, `ENOSPC`) from `close(2)`.
-/
@[extern "syncfs_close"]
opaque close (f : @& SyncFile) : IO Unit

/--
Acquire an advisory `flock(2)` lock on `f` (`LOCK_EX` if `exclusive = true`, else `LOCK_SH`),
blocking until available and retrying `EINTR`. Automatically released by the OS kernel when
`f` is closed or if the owning process crashes.
-/
@[extern "syncfs_lock"]
opaque lock (f : @& SyncFile) (exclusive : Bool := true) : IO Unit

/--
Non-blocking advisory `flock(2)` lock attempt (`LOCK_EX | LOCK_NB` or `LOCK_SH | LOCK_NB`),
retrying `EINTR`. Returns `true` if acquired, `false` if already held (`EWOULDBLOCK`/`EAGAIN`).
-/
@[extern "syncfs_try_lock"]
opaque tryLock (f : @& SyncFile) (exclusive : Bool := true) : IO Bool

/--
Release any advisory `flock(2)` lock held on `f` (`LOCK_UN`), retrying `EINTR`.
-/
@[extern "syncfs_unlock"]
opaque unlock (f : @& SyncFile) : IO Unit

private def withHandle (openAct : IO SyncFile) (k : SyncFile → IO α) : IO α := do
  let f ← openAct
  let res : Except IO.Error α ←
    try
      pure (Except.ok (← k f))
    catch e =>
      pure (Except.error e)
  match res with
  | .ok val =>
    f.close
    return val
  | .error e =>
    try
      f.close
    catch _ =>
      pure ()
    throw e

/--
Scoped helper that opens `path` with `openAppend` and ensures `close` runs even if `k`
throws an exception.

If `k` succeeds, any error returned by `close(2)` is surfaced. If `k` throws an error,
`close` is attempted on a best-effort basis and the original error from `k` is preserved.
-/
def withAppend (path : System.FilePath) (k : SyncFile → IO α) : IO α :=
  withHandle (openAppend path) k

/--
Scoped helper that opens `path` with `openReadWriteAppend` and ensures `close` runs even
if `k` throws an exception (preserving the primary exception from `k`).
-/
def withReadWriteAppend (path : System.FilePath) (k : SyncFile → IO α) : IO α :=
  withHandle (openReadWriteAppend path) k

/--
Scoped helper that opens `path` with `openReadWrite` and ensures `close` runs even
if `k` throws an exception (preserving the primary exception from `k`).
-/
def withReadWrite (path : System.FilePath) (k : SyncFile → IO α) : IO α :=
  withHandle (openReadWrite path) k

/--
Scoped helper that opens `path` with `openCreateTrunc` and ensures `close` runs even
if `k` throws an exception (preserving the primary exception from `k`).
-/
def withCreateTrunc (path : System.FilePath) (k : SyncFile → IO α) : IO α :=
  withHandle (openCreateTrunc path) k

/--
Scoped helper that opens `path` with `openReadOnly` and ensures `close` runs even
if `k` throws an exception (preserving the primary exception from `k`).
-/
def withReadOnly (path : System.FilePath) (k : SyncFile → IO α) : IO α :=
  withHandle (openReadOnly path) k

end SyncFile

end SyncFs
