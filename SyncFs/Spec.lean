module

public import SyncFs.Spec.Contract
public import SyncFs.Spec.PosixModel
public import SyncFs.Spec.Chunking
public import SyncFs.Spec.Composition

/-!
# `SyncFs.Spec` — Formal Crash-Durability Contract & Mechanized Proofs

Optional specification and proof library for `lean-syncfs` (not imported by the `SyncFs`
runtime module, so downstream runtime binaries keep zero proof overhead):

- `SyncFs.Spec.Contract`: abstract crash-safety and durability contracts (`AtomicWriteCrashSafe`,
  `AtomicWriteDurable`, `AtomicWriteRollback`, `WalAppendCrashSafe`, `WalAppendDurable`,
  `AtomicRenameCrashSafe`, `AtomicRenameDurable`) designed to be placed directly in the premises
  of downstream verified storage / consensus theorems.
- `SyncFs.Spec.PosixModel`: adversarial POSIX page-cache + per-directory non-volatile disk
  crash model, positive refinement proofs for `atomicWriteFile`, `writeAllAndSync`, and
  `atomicRename`, plus four mechanized negative counterexamples showing that omitting `syncAll`,
  `syncDir`, syncing the wrong directory, or omitting initial WAL `syncDir` breaks durability.
- `SyncFs.Spec.Chunking`: byte-preservation, POSIX precondition, and termination/existence
  proofs for batched vectored `writev(2)` splitting across `IOV_MAX`, `SYNCFS_MAX_RW_CHUNK`,
  `EINTR`, and arbitrary partial writes.
- `SyncFs.Spec.Composition`: end-to-end composition of `Chunking` with `PosixModel` for
  `atomicWriteFilev` and `writevAllAndSync`, plus the multi-step `SyncTrace` refinement
  capstone (`syncTrace_refines_abstract`) and constructive non-vacuity witness.
-/
