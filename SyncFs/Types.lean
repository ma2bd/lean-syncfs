module

public section

namespace SyncFs

/--
Controls durability strength for flush operations. Default is `.full`.

- `.full`:
  - **Linux:** `fdatasync(2)` for `syncData`, `fsync(2)` for `syncAll` / `syncFile` / `syncDir`.
  - **macOS:** `fcntl(fd, F_FULLFSYNC)` (flushes drive write caches), falling back to `fsync(2)`
    only when `F_FULLFSYNC` fails with `ENOTSUP`, `EINVAL`, or `ENOTTY`.
  - This is the mode corresponding to the crash-durability guarantees in `SyncFs.Spec`.
- `.barrier`:
  - **Linux:** `fdatasync(2)` for `syncData`, `fsync(2)` for `syncAll` / `syncFile` / `syncDir`.
  - **macOS:** `fcntl(fd, F_BARRIERFSYNC)` (when defined, with the same fallback to `fsync(2)`),
    otherwise `fsync(2)`.
  - **Warning (macOS):** `F_BARRIERFSYNC` guarantees write *ordering*, **not** immediate
    power-loss durability (bytes may still reside in the drive's volatile write cache).
    Always use `.full` before acknowledging durable consensus/WAL commits.
- `.none`:
  - No-op durability barrier. Intended for benchmarks and ephemeral tests only.
-/
inductive SyncMode where
  | full
  | barrier
  | none
  deriving Repr, BEq, DecidableEq, Inhabited

/--
Opaque POSIX file descriptor handle for crash-safe I/O.

Backed by a dedicated Lean external class owning a raw POSIX `int fd` (never inspecting
Lean's internal `IO.FS.Handle`). Handles are opened with `O_CLOEXEC`, are single-owner
(not internally mutex-locked, matching thread-per-core WAL usage), and are automatically
closed by the GC finalizer if not explicitly closed via `SyncFile.close`.
-/
opaque SyncFile : Type := Unit

end SyncFs
