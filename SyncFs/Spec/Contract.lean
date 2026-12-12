module

public section

/-!
# `SyncFs.Spec.Contract` — Abstract Crash-Durability Contract for Downstream Proofs

This module defines the abstract crash-recovery contracts satisfied by `lean-syncfs`
operations. Downstream verified storage engines (WALs, Raft/BFT consensus logs,
key-value stores, metadata managers) can import `SyncFs.Spec` and place these
predicates directly in the premises of their own crash-recovery theorems without
modeling POSIX page-cache internals.

- `AtomicWriteCrashSafe` / `AtomicWriteDurable`: crash-atomic all-or-nothing replacement
  for `SyncFs.atomicWriteFile` and `SyncFs.atomicWriteFilev`.
- `WalAppendCrashSafe` / `WalAppendDurable`: prefix-durable append semantics for
  `SyncFs.SyncFile.writeAllAndSync` and `SyncFs.SyncFile.writevAllAndSync`
  (assuming the WAL file's directory entry was persisted with `SyncFs.syncDir`).
- `AtomicRenameCrashSafe` / `AtomicRenameDurable`: crash-atomic rename semantics for
  `SyncFs.atomicRename` (assuming the source inode's data is already durable).
-/

namespace SyncFs.Spec

/-- Logical POSIX file path. -/
abbrev Path := String

/-- Logical byte sequence (abstracting `ByteArray.toList`). -/
abbrev Bytes := List UInt8

/--
Abstract recovered disk state after power loss: maps each file path to its
recovered byte contents (`none` if the file does not exist).
-/
abbrev DiskView := Path → Option Bytes

/--
**Mid-operation crash safety contract for `atomicWriteFile` / `atomicWriteFilev`.**

If power fails at *any* point while replacing `target` (whose previously durable contents
were `oldVal`) with `newBytes` using temporary path `tmp`:
1. `target` recovers to **either** `oldVal` **or** `some newBytes` — never torn,
   never zeroed, and never missing if `oldVal = some _`.
2. Every path `p` other than `target` and `tmp` is completely untouched (`recovered p = oldDisk p`).
-/
@[expose] def AtomicWriteCrashSafe
    (oldDisk : DiskView) (target tmp : Path) (newBytes : Bytes) (recovered : DiskView) : Prop :=
  (recovered target = oldDisk target ∨ recovered target = some newBytes) ∧
  (∀ p, p ≠ target → p ≠ tmp → recovered p = oldDisk p)

/--
**Post-return durability contract for `atomicWriteFile` / `atomicWriteFilev`.**

Once `atomicWriteFile` / `atomicWriteFilev` returns `ok ()`:
1. Across any subsequent crash, `target` is guaranteed to recover to `some newBytes`.
2. The temporary path `tmp` does not exist (`recovered tmp = none`).
3. Every other path `p ≠ target, p ≠ tmp` retains its previously durable contents.
-/
@[expose] def AtomicWriteDurable
    (oldDisk : DiskView) (target tmp : Path) (newBytes : Bytes) (recovered : DiskView) : Prop :=
  recovered target = some newBytes ∧
  recovered tmp = none ∧
  (∀ p, p ≠ target → p ≠ tmp → recovered p = oldDisk p)

/--
**Pre-rename error rollback contract for `atomicWriteFile` / `atomicWriteFilev`.**

If an error occurs before `rename(2)` succeeds and cleanup unlinks `tmp`:
1. `target` retains its previously durable contents `oldDisk target`.
2. Every other path `p ≠ tmp` is untouched.
-/
@[expose] def AtomicWriteRollback
    (oldDisk : DiskView) (target tmp : Path) (recovered : DiskView) : Prop :=
  recovered target = oldDisk target ∧
  (∀ p, p ≠ tmp → recovered p = oldDisk p)

/--
**Mid-operation crash safety contract for `writeAllAndSync` / `writevAllAndSync`.**

Given a durably linked WAL file at `wal` with previously durable contents `oldBytes`,
if power fails at any point while appending `appended`:
1. `wal` recovers to `some (oldBytes ++ p)` for some prefix `p <+: appended`
   (so framed records with length + checksum can safely truncate any torn tail on replay).
2. Every other path `p ≠ wal` is untouched.
-/
@[expose] def WalAppendCrashSafe
    (oldDisk : DiskView) (wal : Path) (oldBytes appended : Bytes) (recovered : DiskView) : Prop :=
  (∃ p, p <+: appended ∧ recovered wal = some (oldBytes ++ p)) ∧
  (∀ q, q ≠ wal → recovered q = oldDisk q)

/--
**Post-return durability contract for `writeAllAndSync` / `writevAllAndSync`.**

Once `writeAllAndSync` / `writevAllAndSync` returns `ok ()` on a durably linked WAL file:
1. Across any subsequent crash, `wal` recovers to `some (oldBytes ++ appended)`.
2. Every other path `q ≠ wal` is untouched.
-/
@[expose] def WalAppendDurable
    (oldDisk : DiskView) (wal : Path) (oldBytes appended : Bytes) (recovered : DiskView) : Prop :=
  recovered wal = some (oldBytes ++ appended) ∧
  (∀ q, q ≠ wal → recovered q = oldDisk q)

/--
**Mid-operation crash safety contract for `atomicRename`.**

Given `src` durably holding `srcBytes`, if power fails mid-`atomicRename src dst`:
1. `dst` recovers to either `oldDisk dst` or `some srcBytes`.
2. `src` recovers to either `some srcBytes` or `none`.
3. Every other path `q ≠ src, q ≠ dst` is untouched.
-/
@[expose] def AtomicRenameCrashSafe
    (oldDisk : DiskView) (src dst : Path) (srcBytes : Bytes) (recovered : DiskView) : Prop :=
  (recovered dst = oldDisk dst ∨ recovered dst = some srcBytes) ∧
  (recovered src = some srcBytes ∨ recovered src = none) ∧
  (∀ q, q ≠ src → q ≠ dst → recovered q = oldDisk q)

/--
**Post-return durability contract for `atomicRename`.**

Once `atomicRename src dst` returns `ok ()` (for `src ≠ dst`):
1. `dst` durably recovers to `some srcBytes`.
2. `src` is removed (`recovered src = none`).
3. Every other path `q ≠ src, q ≠ dst` is untouched.
-/
@[expose] def AtomicRenameDurable
    (oldDisk : DiskView) (src dst : Path) (srcBytes : Bytes) (recovered : DiskView) : Prop :=
  recovered dst = some srcBytes ∧
  recovered src = none ∧
  (∀ q, q ≠ src → q ≠ dst → recovered q = oldDisk q)

end SyncFs.Spec
