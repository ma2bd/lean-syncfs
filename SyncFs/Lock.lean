module

public import SyncFs.File

public section

/-!
# `SyncFs.Lock` — Optional Inter-Process Directory Locking

Provides an opt-in exclusive advisory `flock(2)` directory lock (`DirLock` and
`withDirLock`) following the standard RocksDB/etcd sentinel-file pattern (`<dir>/LOCK`):

- **Crash-safe:** Held in the OS kernel on the open file description; automatically
  released if the process crashes (`SIGKILL`, panic, OOM-kill, or power loss) with
  no stale lockfiles to clean up on restart.
- **No unlink race:** The sentinel file is **never unlinked** on release, preventing the
  classic POSIX unlink-and-recreate lock-bypass race.
- **Explicit lifetime:** Store `DirLock` in your daemon's top-level state (or use the
  scoped `withDirLock`) so Lean's Perceus RC keeps the underlying descriptor open for
  the full protected lifetime.
-/

namespace SyncFs

/--
Exclusive advisory `flock(2)` lock on a directory sentinel file (default `<dir>/LOCK`).

Keep this handle alive for the entire duration you want the directory locked (or use
`SyncFs.withDirLock`). Released automatically on `release`, on GC finalization, or by
the OS kernel if the process crashes. Never unlinks the sentinel file.
-/
structure DirLock where
  private mk ::
  /-- Path of the sentinel lockfile (left in place; never unlinked). -/
  path : System.FilePath
  private handle : SyncFile

namespace DirLock

/--
Try to acquire an exclusive non-blocking `flock(2)` lock on `dir / lockName`.

Returns `some lock` if acquired, or `none` if another process or handle currently holds
the lock. Closes the temporary descriptor immediately on contention so no fd is leaked.
-/
def tryAcquire (dir : System.FilePath) (lockName : String := "LOCK") : IO (Option DirLock) := do
  let lockPath := dir / lockName
  let f ← SyncFile.openReadWrite lockPath
  let acquired ←
    try
      f.tryLock (exclusive := true)
    catch e =>
      try f.close catch _ => pure ()
      throw e
  if acquired then
    return some ⟨lockPath, f⟩
  else
    f.close
    return none

/--
Acquire an exclusive non-blocking `flock(2)` lock on `dir / lockName`, failing fast
with an `IO.Error` if the lock is already held.
-/
def acquire (dir : System.FilePath) (lockName : String := "LOCK") : IO DirLock := do
  match ← tryAcquire dir lockName with
  | some lock => return lock
  | none => throw <| IO.userError s!"directory lock already held: {dir / lockName}"

/--
Acquire an exclusive `flock(2)` lock on `dir / lockName`, blocking until the current
holder releases it or exits.
-/
def acquireBlocking (dir : System.FilePath) (lockName : String := "LOCK") : IO DirLock := do
  let lockPath := dir / lockName
  let f ← SyncFile.openReadWrite lockPath
  try
    f.lock (exclusive := true)
  catch e =>
    try f.close catch _ => pure ()
    throw e
  return ⟨lockPath, f⟩

/--
Release the directory lock by closing its underlying descriptor (idempotent).
Never unlinks the sentinel lockfile.
-/
def release (l : DirLock) : IO Unit :=
  l.handle.close

end DirLock

/--
Scoped helper that acquires an exclusive non-blocking `DirLock` on `dir / lockName`,
runs `k` while keeping the lock handle live across Lean's RC, and releases the lock
on exit (preserving the primary exception if `k` throws).
-/
def withDirLock (dir : System.FilePath) (k : IO α) (lockName : String := "LOCK") : IO α := do
  let lock ← DirLock.acquire dir lockName
  let res : Except IO.Error α ←
    try
      pure (Except.ok (← k))
    catch e =>
      pure (Except.error e)
  match res with
  | .ok val =>
    lock.release
    return val
  | .error e =>
    try
      lock.release
    catch _ =>
      pure ()
    throw e

end SyncFs
