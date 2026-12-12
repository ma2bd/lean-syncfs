module

public import SyncFs.Types
public import SyncFs.File
public import SyncFs.Atomic

/-!
# `SyncFs` — Minimal Crash-Safe POSIX File & Directory Durability

Root module re-exporting:
- `SyncFs.Types`: `SyncFs.SyncMode` and the opaque `SyncFs.SyncFile` handle.
- `SyncFs.File`: POSIX file operations (`openAppend`, `writeAll`, `writevAll`, `syncData`,
  `syncAll`, `writeAllAndSync`, `writevAllAndSync`, `pread`, `pwriteAll`, `size`, `truncate`,
  `close`, `withAppend`).
- `SyncFs.Atomic`: path-based durability and crash-safe replacement (`syncFile`, `syncDir`,
  `atomicRename`, `atomicWriteFile`, `atomicWriteFilev`).
-/
