module

public import SyncFs.Types
public import SyncFs.File
public import SyncFs.Atomic
public import SyncFs.Lock

/-!
# `SyncFs` — Minimal Crash-Safe POSIX File & Directory Durability

Root module re-exporting:
- `SyncFs.Types`: `SyncFs.SyncMode` and the opaque `SyncFs.SyncFile` handle.
- `SyncFs.File`: POSIX file operations (`openAppend`, `openReadWriteAppend`, `openCreateTrunc`,
  `openReadWrite`, `openReadOnly`, `writeAll`, `writevAll`, `syncData`, `syncAll`,
  `writeAllAndSync`, `writevAllAndSync`, `pread`, `pwriteAll`, `size`, `truncate`, `close`,
  `lock`, `tryLock`, `unlock`, and `with*` scoped helpers).
- `SyncFs.Atomic`: path-based durability and crash-safe replacement (`syncFile`, `syncDir`,
  `atomicRename`, `atomicWriteFile`, `atomicWriteFilev`).
- `SyncFs.Lock`: optional inter-process advisory directory locking (`DirLock`, `withDirLock`).
-/
