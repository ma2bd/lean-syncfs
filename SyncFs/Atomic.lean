module

public import SyncFs.Types

public section

namespace SyncFs

/--
Open an existing file (read-only, falling back to read-write if required by the
filesystem or permissions) and flush its data and metadata to durable storage.
-/
@[extern "syncfs_sync_file"]
opaque syncFile (path : @& System.FilePath) (mode : SyncMode := .full) : IO Unit

/--
Open a directory with `O_RDONLY | O_DIRECTORY | O_CLOEXEC` and flush its directory
entries to durable storage (`fsync(2)` on Linux, `F_FULLFSYNC` with fallback on macOS).

An empty path `""` is treated as `"."`. Calling `syncDir` on a non-directory fails with
`ENOTDIR`.
-/
@[extern "syncfs_sync_dir"]
opaque syncDir (dir : @& System.FilePath) (mode : SyncMode := .full) : IO Unit

/--
Atomically rename `src` to `dst` via `rename(2)` and then flush `dst`'s parent
directory via `syncDir` so the directory entry update is durable. When `src` and `dst`
reside in different parent directories, `src`'s parent directory is also synced so the
removal of `src` is durable across power loss.
-/
@[extern "syncfs_atomic_rename"]
opaque atomicRename (src : @& System.FilePath) (dst : @& System.FilePath) (mode : SyncMode := .full) : IO Unit

/--
Crash-safe atomic file replacement:
1. Create a unique temporary file in `path`'s parent directory (`O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC`,
   permission bits `fileMode` defaulting to `0o644`, subject to `umask`).
2. Write all bytes from `data` (borrowed `@&`, zero copy).
3. Flush data and metadata on the temporary file (`syncAll` with `mode`).
4. Close the temporary file descriptor, checking for errors.
5. Atomically `rename(2)` the temporary file over `path` (if `path` is a symlink, the symlink
   itself is replaced per POSIX `rename(2)` semantics).
6. Flush the parent directory (`syncDir` with `mode`).

Paths ending with `/` are rejected immediately with `EISDIR`. Pass `fileMode := 0o600` when
writing secrets (such as private keys or salts) so replacement files are not world-readable.
On any error prior to a successful `rename(2)`, closes and unlinks the temporary file
without overwriting the original `errno` or touching any existing file at `path`.
-/
@[extern "syncfs_atomic_write_file"]
opaque atomicWriteFile (path : @& System.FilePath) (data : @& ByteArray)
    (mode : SyncMode := .full) (fileMode : UInt32 := 0o644) : IO Unit

/--
Vectored variant of `atomicWriteFile` that writes `chunks` via `writev(2)` without
concatenating `ByteArray`s.
-/
@[extern "syncfs_atomic_write_filev"]
opaque atomicWriteFilev (path : @& System.FilePath) (chunks : @& Array ByteArray)
    (mode : SyncMode := .full) (fileMode : UInt32 := 0o644) : IO Unit

end SyncFs
