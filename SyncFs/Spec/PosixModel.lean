module

public import SyncFs.Types
public import SyncFs.Spec.Contract

public section

/-!
# `SyncFs.Spec.PosixModel` — Adversarial POSIX Crash Model & Refinement Proofs

Formalizes a realistic POSIX page-cache + non-volatile disk crash model with:
- Separate volatile vs. durable state for both inode contents and **per-directory** entries.
- Explicit **`Platform`** (`.linux` / `.macos`) and **`SyncFs.SyncMode`** (`.full` / `.barrier` / `.none`)
  semantics (`modeDurableOn`), turning "`mode = .full` for cross-platform durability" into a
  kernel-checked theorem premise rather than prose.
- Explicit **Linux `errseq_t` writeback poisoning (`ioError : Bool`)**, turning "never retry
  `syncData`/`syncAll` after `EIO`" into a formal premise (`st.ioError = false` in `CleanFs`).

Positive refinement theorems (zero `sorry`, zero `Classical.choice`, strictly `Init` + `SyncFs.Types`):
- `atomicWrite_step_crashSafe`, `atomicWrite_durable`, `atomicWrite_preserves_clean`,
  `atomicWrite_preRename_rollback`.
- `walAppend_crashSafe`, `walAppend_durable`, `walAppend_preserves_clean`.
- `walTruncate_crashSafe`, `walTruncate_durable`, `walTruncate_preserves_clean`.
- `atomicRename_crashSafe`, `atomicRename_durable`, `atomicRename_preserves_clean`,
  `atomicRenameCrossDir_durable`, `atomicRenameCrossDir_preserves_clean`.

Seven mechanized negative counterexamples proving every barrier and caller contract is necessary:
1. `omitting_syncAll_breaks_atomicWrite`
2. `omitting_syncDir_breaks_atomicWrite_durability`
3. `syncing_wrong_dir_breaks_atomicWrite_durability`
4. `omitting_initial_syncDir_loses_new_wal`
5. `omitting_syncAll_after_truncate_can_restore_torn_tail`
6. `barrier_on_macos_breaks_atomicWrite_durability`
7. `retrying_sync_after_eio_loses_wal_write`
-/

namespace SyncFs.Spec

/-- Logical inode identifier. -/
abbrev InodeId := Nat

/-- Target POSIX platform modeled by `SyncFs.Spec`. -/
inductive Platform where
  | linux
  | macos
  deriving Repr, DecidableEq

/--
Whether `mode` guarantees power-loss durability (flushing volatile drive caches) on `plat`:
- `.full` is durable on both Linux (`fdatasync`/`fsync`) and macOS (`F_FULLFSYNC`).
- `.barrier` is durable on Linux (`fdatasync`/`fsync`), but on macOS (`F_BARRIERFSYNC`)
  it guarantees write *ordering* only, **not** power-loss durability.
- `.none` is never durable.
-/
@[expose] def modeDurableOn (plat : Platform) (mode : SyncFs.SyncMode) : Bool :=
  match plat, mode with
  | _,      .full    => true
  | .linux, .barrier => true
  | .macos, .barrier => false
  | _,      .none    => false

/-- `SyncMode.full` guarantees power-loss durability on every supported platform. -/
theorem modeDurableOn_full (plat : Platform) : modeDurableOn plat .full = true := by
  cases plat <;> rfl

/-- Classifies unsynced page-cache modifications on an inode for adversarial crash modeling. -/
inductive InodeDirtyKind where
  /-- No unsynced modifications (`durable = volatile`). -/
  | clean
  /-- Unsynced append on top of `durable`: `durable` prefix stays intact, tail may be torn/zeroed. -/
  | append
  /-- Unsynced shrink (`volatile = durable.take len`): crash yields either `durable` or `volatile`. -/
  | truncate
  /-- Unsynced fresh write or in-place overwrite: crash may yield arbitrary bytes. -/
  | overwrite
  deriving Repr, DecidableEq

/--
Per-inode state separating durable non-volatile bytes from volatile OS page-cache bytes,
plus `ioError` modeling Linux `errseq_t` writeback failure poisoning.
-/
structure InodeState where
  /-- Bytes flushed to non-volatile storage (`fsync` / `fdatasync` / `F_FULLFSYNC`). -/
  durable : Bytes
  /-- Bytes currently visible in the OS page cache. -/
  volatile : Bytes
  /-- Classification of pending unsynced modifications. -/
  dirtyKind : InodeDirtyKind
  /-- Set when a prior `syncData`/`syncAll` failed with `EIO` (Linux `errseq_t` poisoning):
      subsequent retries cannot recover the lost dirty pages. -/
  ioError : Bool := false
  deriving Repr, DecidableEq

/--
POSIX filesystem state with separate volatile page-cache and durable storage views
for both directory entries (`volDir` / `durDir`) and inodes (`inodes`).
-/
structure PosixFs where
  /-- Volatile directory table in the OS page cache. -/
  volDir : Path → Option InodeId
  /-- Durable directory table persisted per parent directory by `syncDir`. -/
  durDir : Path → Option InodeId
  /-- Inode table mapping inode IDs to their durable/volatile byte state. -/
  inodes : InodeId → Option InodeState

/--
Adversarial per-inode crash semantics:
- If `st.ioError = false` and `st.durable = st.volatile` (healthy & synced), crash recovery
  yields exact `st.durable`.
- Otherwise, if dirty with `.append` (and `st.ioError = false`), previously synced bytes
  `st.durable` remain intact while the unsynced tail may be arbitrary (`∃ tail, rec = durable ++ tail`).
- If dirty with `.truncate` (and `st.ioError = false`), crash recovery yields either
  `st.durable` or `st.volatile`.
- If dirty with `.overwrite` or poisoned by `st.ioError = true`, crash recovery may yield
  arbitrary bytes (or revert to `st.durable` when poisoned).
-/
@[expose] def InodeCrash (st : InodeState) (recovered : Bytes) : Prop :=
  if st.ioError then
    True
  else if st.durable = st.volatile then
    recovered = st.durable
  else
    match st.dirtyKind with
    | .clean     => recovered = st.durable
    | .append    => ∃ tail, recovered = st.durable ++ tail
    | .truncate  => recovered = st.durable ∨ recovered = st.volatile
    | .overwrite => True

/--
Adversarial POSIX power-loss crash relation `PosixCrash fs recovered`:
- For each path `p`, the kernel may either drop an unsynced directory entry change
  (`recDir p = fs.durDir p`) or persist it early (`recDir p = fs.volDir p`).
- Each existing inode `ino` recovers via `InodeCrash`.
- The recovered `DiskView` resolves each path `p` through `recDir p` and `recInodes`.
-/
@[expose] def PosixCrash (fs : PosixFs) (recovered : DiskView) : Prop :=
  ∃ (recDir : Path → Option InodeId) (recInodes : InodeId → Option Bytes),
    (∀ p, recDir p = fs.durDir p ∨ recDir p = fs.volDir p) ∧
    (∀ ino, match fs.inodes ino, recInodes ino with
      | none, none => True
      | some st, some bs => InodeCrash st bs
      | _, _ => False) ∧
    (∀ p, recovered p = (recDir p).bind recInodes)

/-- The durable `DiskView` of a `PosixFs` (ignoring all unsynced page-cache state). -/
@[expose] def durableDisk (fs : PosixFs) : DiskView :=
  fun p => (fs.durDir p).bind fun ino => (fs.inodes ino).map (·.durable)

/--
A `PosixFs` is *clean* (quiescent and healthy) when its volatile and durable directory
tables coincide, every allocated inode is synced (`durable = volatile`) and unpoisoned
(`ioError = false`), and every directory entry points to an allocated inode.
-/
@[expose] def CleanFs (fs : PosixFs) : Prop :=
  (∀ p, fs.volDir p = fs.durDir p) ∧
  (∀ ino st, fs.inodes ino = some st → st.durable = st.volatile ∧ st.ioError = false) ∧
  (∀ p ino, fs.durDir p = some ino → ∃ st, fs.inodes ino = some st)

/-- Empty clean filesystem (non-vacuity witness for `CleanFs`). -/
@[expose] def emptyFs : PosixFs where
  volDir _ := none
  durDir _ := none
  inodes _ := none

/-- Constructive non-vacuity witness: `emptyFs` satisfies `CleanFs`. -/
theorem emptyFs_clean : CleanFs emptyFs := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro _ _ h; cases h
  · intro _ _ h; cases h

/-! ### Primitive POSIX Operations -/

/-- Create a new empty file at `tmp` bound to fresh inode `ino` (volatile directory only). -/
@[expose] def createFile (fs : PosixFs) (tmp : Path) (ino : InodeId) : PosixFs where
  volDir p := if p = tmp then some ino else fs.volDir p
  durDir := fs.durDir
  inodes i := if i = ino then some ⟨[], [], .clean, false⟩ else fs.inodes i

/-- Write `data` to inode `ino` in the volatile page cache (non-append write). -/
@[expose] def writeInode (fs : PosixFs) (ino : InodeId) (data : Bytes) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, data, .overwrite, st.ioError⟩
    else
      fs.inodes i

/-- Append `data` to inode `ino` in the volatile page cache. -/
@[expose] def appendInode (fs : PosixFs) (ino : InodeId) (data : Bytes) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, st.volatile ++ data, .append, st.ioError⟩
    else
      fs.inodes i

/-- Shrink/truncate inode `ino` to `len` bytes in the volatile page cache (`ftruncate(2)`). -/
@[expose] def truncateInode (fs : PosixFs) (ino : InodeId) (len : Nat) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, st.volatile.take len, .truncate, st.ioError⟩
    else
      fs.inodes i

/--
Flush inode `ino` under `(plat, mode)`:
- When `modeDurableOn plat mode = true` and `st.ioError = false`, flushes `durable := volatile`.
- When `modeDurableOn plat mode = false` (`.none`, or `.barrier` on `.macos`) or `st.ioError = true`
  (Linux `errseq_t` poisoning after a prior `EIO`), durability is **not** established.
-/
@[expose] def syncInode (plat : Platform) (mode : SyncFs.SyncMode)
    (fs : PosixFs) (ino : InodeId) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st =>
        if modeDurableOn plat mode && !st.ioError then
          ⟨st.volatile, st.volatile, .clean, false⟩
        else
          st
    else
      fs.inodes i

/--
Models a failed `syncData`/`syncAll` (`EIO`) under Linux `errseq_t` semantics:
dirty pages are dropped/poisoned (`ioError := true`), so a subsequent retry of `syncInode`
cannot guarantee that the lost dirty bytes reached disk.
-/
@[expose] def failSyncInode (fs : PosixFs) (ino : InodeId) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, st.volatile, .overwrite, true⟩
    else
      fs.inodes i

/-- Atomic POSIX `rename(src, dst)` in the volatile directory table. -/
@[expose] def renamePath (fs : PosixFs) (src dst : Path) : PosixFs where
  volDir p :=
    if p = dst then fs.volDir src
    else if p = src then none
    else fs.volDir p
  durDir := fs.durDir
  inodes := fs.inodes

/-- Unlink `p` from the volatile directory table. -/
@[expose] def unlinkPath (fs : PosixFs) (p : Path) : PosixFs where
  volDir q := if q = p then none else fs.volDir q
  durDir := fs.durDir
  inodes := fs.inodes

/--
Per-directory durability barrier (`syncDir dir mode`) on `plat`:
When `modeDurableOn plat mode = true`, flushes volatile directory entries **only** for
paths `p` with `parentOf p = dir`. When `modeDurableOn plat mode = false` (`.none`, or
`.barrier` on `.macos`), `durDir` is unchanged.
-/
@[expose] def syncDirFs (plat : Platform) (mode : SyncFs.SyncMode)
    (parentOf : Path → Path) (dir : Path) (fs : PosixFs) : PosixFs where
  volDir := fs.volDir
  durDir p := if modeDurableOn plat mode && parentOf p = dir then fs.volDir p else fs.durDir p
  inodes := fs.inodes

/-! ### Helper Lemmas -/

private theorem inodeCrash_synced {st : InodeState} {bs : Bytes}
    (hSync : st.durable = st.volatile) (hHealthy : st.ioError = false)
    (hCrash : InodeCrash st bs) :
    bs = st.durable := by
  unfold InodeCrash at hCrash
  simp only [hHealthy, Bool.false_eq_true, ↓reduceIte, hSync] at hCrash
  rw [hSync]
  exact hCrash

private theorem recInode_of_some {fs : PosixFs} {recInodes : InodeId → Option Bytes}
    (hIno : ∀ ino, match fs.inodes ino, recInodes ino with
      | none, none => True
      | some st, some bs => InodeCrash st bs
      | _, _ => False)
    {ino : InodeId} {st : InodeState} (hGet : fs.inodes ino = some st) :
    ∃ bs, recInodes ino = some bs ∧ InodeCrash st bs := by
  have h := hIno ino
  rw [hGet] at h
  cases hRec : recInodes ino with
  | none =>
    rw [hRec] at h
    exact False.elim h
  | some bs =>
    rw [hRec] at h
    exact ⟨bs, rfl, h⟩

private theorem recInode_synced {fs : PosixFs} {recInodes : InodeId → Option Bytes}
    (hIno : ∀ ino, match fs.inodes ino, recInodes ino with
      | none, none => True
      | some st, some bs => InodeCrash st bs
      | _, _ => False)
    {ino : InodeId} {st : InodeState}
    (hGet : fs.inodes ino = some st)
    (hCleanSt : st.durable = st.volatile ∧ st.ioError = false) :
    recInodes ino = some st.durable := by
  obtain ⟨bs, hRec, hCrash⟩ := recInode_of_some hIno hGet
  rw [inodeCrash_synced hCleanSt.1 hCleanSt.2 hCrash] at hRec
  exact hRec

/-- In a clean filesystem, any crash recovers the exact `durableDisk`. -/
theorem cleanFs_crash_eq {fs : PosixFs} {rec : DiskView}
    (hClean : CleanFs fs) (hCrash : PosixCrash fs rec) :
    ∀ p, rec p = durableDisk fs p := by
  obtain ⟨hDirEq, hSynced, hValid⟩ := hClean
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  intro p
  rw [hRecView p]
  have hdp : recDir p = fs.durDir p := by
    cases hRecDir p with
    | inl h => exact h
    | inr h => rw [h, hDirEq p]
  rw [hdp]
  unfold durableDisk
  cases hCur : fs.durDir p with
  | none => rfl
  | some ino =>
    obtain ⟨st, hSt⟩ := hValid p ino hCur
    have hRec := recInode_synced hRecIno hSt (hSynced ino st hSt)
    simp [hSt, hRec]

/-- Constructive non-vacuity witness: every `CleanFs` admits a `PosixCrash` (namely `durableDisk`). -/
theorem cleanFs_crash_exists {fs : PosixFs} (hClean : CleanFs fs) :
    PosixCrash fs (durableDisk fs) := by
  refine ⟨fs.durDir, fun ino => (fs.inodes ino).map (·.durable),
    fun _ => Or.inl rfl, ?_, fun _ => rfl⟩
  intro ino
  dsimp only
  cases hGet : fs.inodes ino with
  | none => trivial
  | some st =>
    have ⟨hSync, hHealthy⟩ := hClean.2.1 ino st hGet
    simp [InodeCrash, hHealthy, hSync]

/-! ### 1. Six-Step `atomicWriteFile` / `atomicWriteFilev` Protocol -/

/-- Intermediate states of the 6-step `atomicWriteFile` / `atomicWriteFilev` protocol. -/
inductive AtomicWriteStep where
  /-- Initial clean state before step 1. -/
  | init
  /-- After step 1: `open(tmp, O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC)`. -/
  | createdTmp
  /-- After step 2: `writeAll` / `writevAll` to `tmp`. -/
  | writtenTmp
  /-- After steps 3–4: `syncAll` on `tmp` followed by checked `close(tmp)`. -/
  | syncedTmp
  /-- After step 5: `rename(tmp, target)`. -/
  | renamed
  /-- After step 6: `syncDir(parentOf target)` (protocol complete). -/
  | done
  deriving Repr, DecidableEq

/-- Execute `atomicWriteFile` from `fs0` up to `step` under `(plat, mode)`. -/
@[expose] def atomicWriteState (plat : Platform) (mode : SyncFs.SyncMode)
    (parentOf : Path → Path) (fs0 : PosixFs)
    (target tmp : Path) (ino : InodeId) (newBytes : Bytes) : AtomicWriteStep → PosixFs
  | .init       => fs0
  | .createdTmp => createFile fs0 tmp ino
  | .writtenTmp => writeInode (createFile fs0 tmp ino) ino newBytes
  | .syncedTmp  => syncInode plat mode (writeInode (createFile fs0 tmp ino) ino newBytes) ino
  | .renamed    => renamePath
                     (syncInode plat mode (writeInode (createFile fs0 tmp ino) ino newBytes) ino)
                     tmp target
  | .done       => syncDirFs plat mode parentOf (parentOf target)
                     (renamePath
                       (syncInode plat mode (writeInode (createFile fs0 tmp ino) ino newBytes) ino)
                       tmp target)

private theorem atomicWrite_other_inode_unchanged
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {target tmp : Path} {ino other : InodeId} {newBytes : Bytes}
    (step : AtomicWriteStep) (hNe : other ≠ ino) :
    (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step).inodes other =
      fs0.inodes other := by
  cases step <;> simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hNe]

private theorem atomicWrite_fresh_not_referenced
    {fs0 : PosixFs} {ino : InodeId} {p : Path}
    (hClean : CleanFs fs0) (hFreshIno : fs0.inodes ino = none) :
    fs0.durDir p ≠ some ino := by
  intro hEq
  obtain ⟨st, hSt⟩ := hClean.2.2 p ino hEq
  rw [hFreshIno] at hSt
  cases hSt

private theorem atomicWrite_frame_path
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {target tmp p : Path} {ino : InodeId} {newBytes : Bytes}
    {rec : DiskView} (step : AtomicWriteStep)
    (hClean : CleanFs fs0) (hFreshIno : fs0.inodes ino = none)
    (hCrash : PosixCrash (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step) rec)
    (hNeTarget : p ≠ target) (hNeTmp : p ≠ tmp) :
    rec p = durableDisk fs0 p := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  rw [hRecView p]
  have hDirStep :
      (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step).durDir p = fs0.durDir p ∧
      (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step).volDir p = fs0.durDir p := by
    cases step <;>
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
            hNeTarget, hNeTmp, hClean.1 p]
  have hdp : recDir p = fs0.durDir p := by
    cases hRecDir p with
    | inl h => rw [h, hDirStep.1]
    | inr h => rw [h, hDirStep.2]
  rw [hdp]
  unfold durableDisk
  cases hCur : fs0.durDir p with
  | none => rfl
  | some other =>
    have hNeIno : other ≠ ino := by
      intro hEq
      subst hEq
      exact atomicWrite_fresh_not_referenced hClean hFreshIno hCur
    obtain ⟨st, hSt⟩ := hClean.2.2 p other hCur
    have hInoStep :
        (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step).inodes other = some st := by
      rw [atomicWrite_other_inode_unchanged step hNeIno, hSt]
    have hRec := recInode_synced hRecIno hInoStep (hClean.2.1 other st hSt)
    simp [hSt, hRec]

/--
**Theorem (Crash Safety at Every Step of `atomicWriteFile` / `atomicWriteFilev`).**

Requires `modeDurableOn plat mode = true` (always satisfied by `mode = .full` on both
Linux and macOS). Crashing at **any** step of the 6-step protocol satisfies `AtomicWriteCrashSafe`.
-/
theorem atomicWrite_step_crashSafe
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {target tmp : Path} {ino : InodeId} {newBytes : Bytes}
    {rec : DiskView} (step : AtomicWriteStep)
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hCrash : PosixCrash (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step) rec) :
    AtomicWriteCrashSafe (durableDisk fs0) target tmp newBytes rec := by
  refine ⟨?_, fun p hpT hpTmp => atomicWrite_frame_path step hClean hFreshIno hCrash hpT hpTmp⟩
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  rw [hRecView target]
  have hTargetOld :
      recDir target = fs0.durDir target →
      (recDir target).bind recInodes = durableDisk fs0 target := by
    intro hEq
    rw [hEq]
    unfold durableDisk
    cases hCur : fs0.durDir target with
    | none => rfl
    | some other =>
      have hNeIno : other ≠ ino := by
        intro h
        subst h
        exact atomicWrite_fresh_not_referenced hClean hFreshIno hCur
      obtain ⟨st, hSt⟩ := hClean.2.2 target other hCur
      have hInoStep :
          (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step).inodes other = some st := by
        rw [atomicWrite_other_inode_unchanged step hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoStep (hClean.2.1 other st hSt)
      simp [hSt, hRec]
  have hTargetNew :
      (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step).inodes ino =
        some ⟨newBytes, newBytes, .clean, false⟩ →
      recDir target = some ino →
      (recDir target).bind recInodes = some newBytes := by
    intro hInoNew hEq
    rw [hEq]
    have hRec := recInode_synced hRecIno hInoNew ⟨rfl, rfl⟩
    simp [hRec]
  have hTNeTmp : target ≠ tmp := Ne.symm hNe
  cases step with
  | init =>
    apply Or.inl
    apply hTargetOld
    cases hRecDir target with
    | inl h => exact h
    | inr h =>
      simp only [atomicWriteState, hClean.1 target] at h
      exact h
  | createdTmp =>
    apply Or.inl
    apply hTargetOld
    cases hRecDir target with
    | inl h => exact h
    | inr h =>
      simp [atomicWriteState, createFile, hTNeTmp, hClean.1 target] at h
      exact h
  | writtenTmp =>
    apply Or.inl
    apply hTargetOld
    cases hRecDir target with
    | inl h => exact h
    | inr h =>
      simp [atomicWriteState, createFile, writeInode, hTNeTmp, hClean.1 target] at h
      exact h
  | syncedTmp =>
    apply Or.inl
    apply hTargetOld
    cases hRecDir target with
    | inl h => exact h
    | inr h =>
      simp [atomicWriteState, createFile, writeInode, syncInode, hTNeTmp, hClean.1 target] at h
      exact h
  | renamed =>
    cases hRecDir target with
    | inl h =>
      apply Or.inl
      apply hTargetOld
      simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath] using h
    | inr h =>
      apply Or.inr
      apply hTargetNew
      · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, hDur]
      · simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath] using h
  | done =>
    apply Or.inr
    apply hTargetNew
    · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur]
    · cases hRecDir target with
      | inl h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur] using h
      | inr h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] using h

/--
**Theorem (Post-Return Durability of `atomicWriteFile` / `atomicWriteFilev`).**

Requires `modeDurableOn plat mode = true` (always satisfied by `SyncMode.full`) and
`parentOf tmp = parentOf target`.
-/
theorem atomicWrite_durable
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {target tmp : Path} {ino : InodeId} {newBytes : Bytes}
    {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hSameDir : parentOf tmp = parentOf target)
    (hCrash : PosixCrash (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes .done) rec) :
    AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  have hFrame : ∀ p, p ≠ target → p ≠ tmp → rec p = durableDisk fs0 p :=
    fun p hpT hpTmp => atomicWrite_frame_path .done hClean hFreshIno hCrash hpT hpTmp
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  refine ⟨?_, ?_, hFrame⟩
  · rw [hRecView target]
    have hDirT : recDir target = some ino := by
      cases hRecDir target with
      | inl h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur] using h
      | inr h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] using h
    have hInoNew : (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes .done).inodes ino =
        some ⟨newBytes, newBytes, .clean, false⟩ := by
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur]
    rw [hDirT]
    have hRec := recInode_synced hRecIno hInoNew ⟨rfl, rfl⟩
    simp [hRec]
  · rw [hRecView tmp]
    have hDirTmp : recDir tmp = none := by
      cases hRecDir tmp with
      | inl h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               hDur, hNe, hSameDir] using h
      | inr h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               hNe] using h
    simp [hDirTmp]

/-- Completing `atomicWriteFile` under a durable `(plat, mode)` preserves `CleanFs`. -/
theorem atomicWrite_preserves_clean
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {target tmp : Path} {ino : InodeId} {newBytes : Bytes}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hSameDir : parentOf tmp = parentOf target) :
    CleanFs (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes .done) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    by_cases hpT : p = target
    · subst hpT
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur]
    · by_cases hpTmp : p = tmp
      · subst hpTmp
        simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hDur, hpT, hSameDir]
      · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hpT, hpTmp, hClean.1 p]
  · intro i st hGet
    by_cases hi : i = ino
    · subst hi
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur] at hGet
      rw [← hGet]
      exact ⟨rfl, rfl⟩
    · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hi] at hGet
      exact hClean.2.1 i st hGet
  · intro p i hDir
    by_cases hpT : p = target
    · subst hpT
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur] at hDir
      subst hDir
      exact ⟨⟨newBytes, newBytes, .clean, false⟩, by
        simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur]⟩
    · by_cases hpTmp : p = tmp
      · subst hpTmp
        simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hDur, hpT, hSameDir] at hDir
      · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hpT, hpTmp, hClean.1 p] at hDir
        obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
        by_cases hi : i = ino
        · subst hi
          exact ⟨⟨newBytes, newBytes, .clean, false⟩, by
            simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hDur]⟩
        · exact ⟨st, by
            simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hi, hSt]⟩

/-- Pre-rename error rollback of `atomicWriteFile` / `atomicWriteFilev`. -/
theorem atomicWrite_preRename_rollback
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {target tmp : Path} {ino : InodeId} {newBytes : Bytes}
    {rec : DiskView} (step : AtomicWriteStep)
    (hPreRename : step = .createdTmp ∨ step = .writtenTmp ∨ step = .syncedTmp)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hCrash : PosixCrash
      (unlinkPath (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step) tmp) rec) :
    AtomicWriteRollback (durableDisk fs0) target tmp rec := by
  have hEveryOther : ∀ p, p ≠ tmp → rec p = durableDisk fs0 p := by
    intro p hpTmp
    obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
    rw [hRecView p]
    have hDirEq :
        (unlinkPath (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step) tmp).durDir p = fs0.durDir p ∧
        (unlinkPath (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step) tmp).volDir p = fs0.durDir p := by
      rcases hPreRename with rfl | rfl | rfl <;>
        simp [unlinkPath, atomicWriteState, createFile, writeInode, syncInode, hpTmp, hClean.1 p]
    have hdp : recDir p = fs0.durDir p := by
      cases hRecDir p with
      | inl h => rw [h, hDirEq.1]
      | inr h => rw [h, hDirEq.2]
    rw [hdp]
    unfold durableDisk
    cases hCur : fs0.durDir p with
    | none => rfl
    | some other =>
      have hNeIno : other ≠ ino := by
        intro hEq
        subst hEq
        exact atomicWrite_fresh_not_referenced hClean hFreshIno hCur
      obtain ⟨st, hSt⟩ := hClean.2.2 p other hCur
      have hInoUnchanged :
          (unlinkPath (atomicWriteState plat mode parentOf fs0 target tmp ino newBytes step) tmp).inodes other = some st := by
        simp [unlinkPath, atomicWrite_other_inode_unchanged step hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoUnchanged (hClean.2.1 other st hSt)
      simp [hSt, hRec]
  exact ⟨hEveryOther target (Ne.symm hNe), hEveryOther⟩

/-! ### 2. WAL `writeAllAndSync` / `writevAllAndSync` Protocol -/

/--
**Theorem (Mid-Call Crash Safety for WAL `writeAllAndSync` / `writevAllAndSync`).**

Given a clean (healthy, unpoisoned), durably linked, non-aliased WAL file at `wal` holding
`oldBytes`, crashing after `writeAll` / `writevAll` before `syncData` preserves every
previously synced byte (`∃ tail, rec wal = some (oldBytes ++ tail)`) and leaves all other
paths untouched.
-/
theorem walAppend_crashSafe
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {appended : Bytes} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (appendInode fs0 ino appended) rec) :
    WalAppendCrashSafe (durableDisk fs0) wal st0.durable rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have ⟨hSync0, hHealthy0⟩ := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [appendInode, hWalDir] using h
      | inr h => simpa [appendInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (appendInode fs0 ino appended).inodes ino =
        some ⟨st0.durable, st0.durable ++ appended, .append, false⟩ := by
      simp only [appendInode, ↓reduceIte, hWalIno, Option.map_some]
      rw [hSync0, hHealthy0]
    obtain ⟨bs, hRec, hInoCrash⟩ := recInode_of_some hRecIno hInoW
    simp only [Option.bind_some, hRec]
    unfold InodeCrash at hInoCrash
    simp only [Bool.false_eq_true, ↓reduceIte] at hInoCrash
    split at hInoCrash
    · refine ⟨[], ?_⟩
      simp [hInoCrash]
    · obtain ⟨tail, hTail⟩ := hInoCrash
      exact ⟨tail, congrArg some hTail⟩
  · intro q hqNe
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => simpa [appendInode] using h
      | inr h => simpa [appendInode, hClean.1 q] using h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      have hNeIno : other ≠ ino := by
        intro hEq
        subst hEq
        exact hNoAlias q hqNe hCur
      obtain ⟨st, hSt⟩ := hClean.2.2 q other hCur
      have hInoQ : (appendInode fs0 ino appended).inodes other = some st := by
        simp [appendInode, hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoQ (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/--
**Theorem (Post-Return Durability for WAL `writeAllAndSync` / `writevAllAndSync`).**

Requires `modeDurableOn plat mode = true` (always satisfied by `SyncMode.full`) and a
clean/unpoisoned, durably linked, non-aliased WAL file (`hClean`, `hWalDir`).
-/
theorem walAppend_durable
    {plat : Platform} {mode : SyncFs.SyncMode}
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {appended : Bytes} {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (syncInode plat mode (appendInode fs0 ino appended) ino) rec) :
    WalAppendDurable (durableDisk fs0) wal st0.durable appended rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have ⟨hSync0, hHealthy0⟩ := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [syncInode, appendInode, hWalDir] using h
      | inr h => simpa [syncInode, appendInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (syncInode plat mode (appendInode fs0 ino appended) ino).inodes ino =
        some ⟨st0.durable ++ appended, st0.durable ++ appended, .clean, false⟩ := by
      simp only [syncInode, appendInode, ↓reduceIte, hWalIno, Option.map_some, hDur, hHealthy0,
                 Bool.not_false, Bool.and_self]
      rw [hSync0]
    have hRec := recInode_synced hRecIno hInoW ⟨rfl, rfl⟩
    simp [hRec]
  · intro q hqNe
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => simpa [syncInode, appendInode] using h
      | inr h => simpa [syncInode, appendInode, hClean.1 q] using h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      have hNeIno : other ≠ ino := by
        intro hEq
        subst hEq
        exact hNoAlias q hqNe hCur
      obtain ⟨st, hSt⟩ := hClean.2.2 q other hCur
      have hInoQ : (syncInode plat mode (appendInode fs0 ino appended) ino).inodes other = some st := by
        simp [syncInode, appendInode, hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoQ (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Completing `writeAllAndSync` under a durable `(plat, mode)` preserves `CleanFs`. -/
theorem walAppend_preserves_clean
    {plat : Platform} {mode : SyncFs.SyncMode}
    {fs0 : PosixFs} {ino : InodeId} {appended : Bytes}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0) :
    CleanFs (syncInode plat mode (appendInode fs0 ino appended) ino) := by
  refine ⟨hClean.1, ?_, ?_⟩
  · intro i st hGet
    by_cases hi : i = ino
    · subst hi
      simp only [syncInode, appendInode, ↓reduceIte, Option.map_map] at hGet
      cases h0 : fs0.inodes i with
      | none => rw [h0] at hGet; cases hGet
      | some st0 =>
        have hHealthy0 := (hClean.2.1 i st0 h0).2
        rw [h0] at hGet
        simp [hDur, hHealthy0] at hGet
        rw [← hGet]
        exact ⟨rfl, rfl⟩
    · simp [syncInode, appendInode, hi] at hGet
      exact hClean.2.1 i st hGet
  · intro p i hDir
    obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
    by_cases hi : i = ino
    · subst hi
      have hHealthy := (hClean.2.1 i st hSt).2
      exact ⟨⟨st.volatile ++ appended, st.volatile ++ appended, .clean, false⟩, by
        simp [syncInode, appendInode, hSt, hDur, hHealthy]⟩
    · exact ⟨st, by simp [syncInode, appendInode, hi, hSt]⟩

/-! ### 2b. WAL Recovery `truncate` + `syncAll` Protocol -/

/-- Mid-call crash safety for WAL recovery `truncate` + `syncAll`. -/
theorem walTruncate_crashSafe
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {newLen : Nat} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (truncateInode fs0 ino newLen) rec) :
    WalTruncateCrashSafe (durableDisk fs0) wal st0.durable newLen rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have ⟨hSync0, hHealthy0⟩ := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [truncateInode, hWalDir] using h
      | inr h => simpa [truncateInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (truncateInode fs0 ino newLen).inodes ino =
        some ⟨st0.durable, st0.durable.take newLen, .truncate, false⟩ := by
      simp only [truncateInode, ↓reduceIte, hWalIno, Option.map_some]
      rw [hSync0, hHealthy0]
    obtain ⟨bs, hRec, hInoCrash⟩ := recInode_of_some hRecIno hInoW
    simp only [Option.bind_some, hRec]
    unfold InodeCrash at hInoCrash
    simp only [Bool.false_eq_true, ↓reduceIte] at hInoCrash
    split at hInoCrash
    · exact Or.inl (congrArg some hInoCrash)
    · rcases hInoCrash with hOld | hNew
      · exact Or.inl (congrArg some hOld)
      · exact Or.inr (congrArg some hNew)
  · intro q hqNe
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => simpa [truncateInode] using h
      | inr h => simpa [truncateInode, hClean.1 q] using h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      have hNeIno : other ≠ ino := by
        intro hEq; subst hEq; exact hNoAlias q hqNe hCur
      obtain ⟨st, hSt⟩ := hClean.2.2 q other hCur
      have hInoQ : (truncateInode fs0 ino newLen).inodes other = some st := by
        simp [truncateInode, hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoQ (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Post-return durability for WAL recovery `truncate` + `syncAll` under durable `(plat, mode)`. -/
theorem walTruncate_durable
    {plat : Platform} {mode : SyncFs.SyncMode}
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {newLen : Nat} {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (syncInode plat mode (truncateInode fs0 ino newLen) ino) rec) :
    WalTruncateDurable (durableDisk fs0) wal st0.durable newLen rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have ⟨hSync0, hHealthy0⟩ := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [syncInode, truncateInode, hWalDir] using h
      | inr h => simpa [syncInode, truncateInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (syncInode plat mode (truncateInode fs0 ino newLen) ino).inodes ino =
        some ⟨st0.durable.take newLen, st0.durable.take newLen, .clean, false⟩ := by
      simp only [syncInode, truncateInode, ↓reduceIte, hWalIno, Option.map_some, hDur, hHealthy0,
                 Bool.not_false, Bool.and_self]
      rw [hSync0]
    have hRec := recInode_synced hRecIno hInoW ⟨rfl, rfl⟩
    simp [hRec]
  · intro q hqNe
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => simpa [syncInode, truncateInode] using h
      | inr h => simpa [syncInode, truncateInode, hClean.1 q] using h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      have hNeIno : other ≠ ino := by
        intro hEq; subst hEq; exact hNoAlias q hqNe hCur
      obtain ⟨st, hSt⟩ := hClean.2.2 q other hCur
      have hInoQ : (syncInode plat mode (truncateInode fs0 ino newLen) ino).inodes other = some st := by
        simp [syncInode, truncateInode, hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoQ (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Completing `truncate` + `syncAll` under a durable `(plat, mode)` preserves `CleanFs`. -/
theorem walTruncate_preserves_clean
    {plat : Platform} {mode : SyncFs.SyncMode}
    {fs0 : PosixFs} {ino : InodeId} {newLen : Nat}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0) :
    CleanFs (syncInode plat mode (truncateInode fs0 ino newLen) ino) := by
  refine ⟨hClean.1, ?_, ?_⟩
  · intro i st hGet
    by_cases hi : i = ino
    · subst hi
      simp only [syncInode, truncateInode, ↓reduceIte, Option.map_map] at hGet
      cases h0 : fs0.inodes i with
      | none => rw [h0] at hGet; cases hGet
      | some st0 =>
        have hHealthy0 := (hClean.2.1 i st0 h0).2
        rw [h0] at hGet
        simp [hDur, hHealthy0] at hGet
        rw [← hGet]
        exact ⟨rfl, rfl⟩
    · simp [syncInode, truncateInode, hi] at hGet
      exact hClean.2.1 i st hGet
  · intro p i hDir
    obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
    by_cases hi : i = ino
    · subst hi
      have hHealthy := (hClean.2.1 i st hSt).2
      exact ⟨⟨st.volatile.take newLen, st.volatile.take newLen, .clean, false⟩, by
        simp [syncInode, truncateInode, hSt, hDur, hHealthy]⟩
    · exact ⟨st, by simp [syncInode, truncateInode, hi, hSt]⟩

/-! ### 3. `atomicRename` Protocol -/

/-- Mid-call crash safety of `atomicRename`. -/
theorem atomicRename_crashSafe
    {fs0 : PosixFs} {src dst : Path} {ino : InodeId} {st0 : InodeState}
    {rec : DiskView}
    (hClean : CleanFs fs0)
    (hSrcDir : fs0.durDir src = some ino)
    (hSrcIno : fs0.inodes ino = some st0)
    (hNe : src ≠ dst)
    (hCrash : PosixCrash (renamePath fs0 src dst) rec) :
    AtomicRenameCrashSafe (durableDisk fs0) src dst st0.durable rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hInoOf : ∀ p i, fs0.durDir p = some i → ∃ st, fs0.inodes i = some st ∧ recInodes i = some st.durable := by
    intro p i hDir
    obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
    exact ⟨st, hSt, recInode_synced hRecIno hSt (hClean.2.1 i st hSt)⟩
  have hRecSrcIno : recInodes ino = some st0.durable :=
    recInode_synced hRecIno hSrcIno (hClean.2.1 ino st0 hSrcIno)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRecView dst]
    cases hRecDir dst with
    | inl h =>
      apply Or.inl
      simp only [renamePath] at h
      rw [h]
      unfold durableDisk
      cases hCur : fs0.durDir dst with
      | none => rfl
      | some other =>
        obtain ⟨st, hSt, hRec⟩ := hInoOf dst other hCur
        simp [hSt, hRec]
    | inr h =>
      apply Or.inr
      simp [renamePath, hClean.1 src, hSrcDir] at h
      rw [h]
      simp [hRecSrcIno]
  · rw [hRecView src]
    cases hRecDir src with
    | inl h =>
      apply Or.inl
      simp [renamePath, hSrcDir] at h
      rw [h]
      simp [hRecSrcIno]
    | inr h =>
      apply Or.inr
      simp [renamePath, hNe] at h
      rw [h]
      rfl
  · intro q hqSrc hqDst
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => exact h
      | inr h =>
        simp [renamePath, hqDst, hqSrc, hClean.1 q] at h
        exact h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      obtain ⟨st, hSt, hRec⟩ := hInoOf q other hCur
      simp [hSt, hRec]

/-- Post-return durability of same-directory `atomicRename` under durable `(plat, mode)`. -/
theorem atomicRename_durable
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {src dst : Path} {ino : InodeId} {st0 : InodeState}
    {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hSrcDir : fs0.durDir src = some ino)
    (hSrcIno : fs0.inodes ino = some st0)
    (hNe : src ≠ dst)
    (hSameDir : parentOf src = parentOf dst)
    (hCrash : PosixCrash (syncDirFs plat mode parentOf (parentOf dst) (renamePath fs0 src dst)) rec) :
    AtomicRenameDurable (durableDisk fs0) src dst st0.durable rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hRecSrcIno : recInodes ino = some st0.durable :=
    recInode_synced hRecIno hSrcIno (hClean.2.1 ino st0 hSrcIno)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRecView dst]
    have hDirD : recDir dst = some ino := by
      cases hRecDir dst with
      | inl h => simpa [syncDirFs, renamePath, hDur, hClean.1 src, hSrcDir] using h
      | inr h => simpa [syncDirFs, renamePath, hClean.1 src, hSrcDir] using h
    rw [hDirD]
    simp [hRecSrcIno]
  · rw [hRecView src]
    have hDirS : recDir src = none := by
      cases hRecDir src with
      | inl h => simpa [syncDirFs, renamePath, hDur, hNe, hSameDir] using h
      | inr h => simpa [syncDirFs, renamePath, hNe] using h
    simp [hDirS]
  · intro q hqSrc hqDst
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => simpa [syncDirFs, renamePath, hqDst, hqSrc, hClean.1 q] using h
      | inr h => simpa [syncDirFs, renamePath, hqDst, hqSrc, hClean.1 q] using h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      obtain ⟨st, hSt⟩ := hClean.2.2 q other hCur
      have hRec := recInode_synced hRecIno hSt (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Completing a same-directory `atomicRename` under durable `(plat, mode)` preserves `CleanFs`. -/
theorem atomicRename_preserves_clean
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {src dst : Path}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hSameDir : parentOf src = parentOf dst) :
    CleanFs (syncDirFs plat mode parentOf (parentOf dst) (renamePath fs0 src dst)) := by
  refine ⟨?_, hClean.2.1, ?_⟩
  · intro p
    by_cases hpD : p = dst
    · subst hpD
      simp [syncDirFs, renamePath, hDur]
    · by_cases hpS : p = src
      · subst hpS
        simp [syncDirFs, renamePath, hDur, hpD, hSameDir]
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p]
  · intro p i hDir
    by_cases hpD : p = dst
    · subst hpD
      simp [syncDirFs, renamePath, hDur, hClean.1 src] at hDir
      exact hClean.2.2 src i hDir
    · by_cases hpS : p = src
      · subst hpS
        simp [syncDirFs, renamePath, hDur, hpD, hSameDir] at hDir
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p] at hDir
        exact hClean.2.2 p i hDir

/-- Post-return durability of general / cross-directory `atomicRename` under durable `(plat, mode)`. -/
theorem atomicRenameCrossDir_durable
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {src dst : Path} {ino : InodeId} {st0 : InodeState}
    {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hSrcDir : fs0.durDir src = some ino)
    (hSrcIno : fs0.inodes ino = some st0)
    (hNe : src ≠ dst)
    (hCrash : PosixCrash
      (syncDirFs plat mode parentOf (parentOf src)
        (syncDirFs plat mode parentOf (parentOf dst) (renamePath fs0 src dst))) rec) :
    AtomicRenameDurable (durableDisk fs0) src dst st0.durable rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hRecSrcIno : recInodes ino = some st0.durable :=
    recInode_synced hRecIno hSrcIno (hClean.2.1 ino st0 hSrcIno)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRecView dst]
    have hDirD : recDir dst = some ino := by
      cases hRecDir dst with
      | inl h => simpa [syncDirFs, renamePath, hDur, hClean.1 src, hSrcDir] using h
      | inr h => simpa [syncDirFs, renamePath, hClean.1 src, hSrcDir] using h
    rw [hDirD]
    simp [hRecSrcIno]
  · rw [hRecView src]
    have hDirS : recDir src = none := by
      cases hRecDir src with
      | inl h => simpa [syncDirFs, renamePath, hDur, hNe] using h
      | inr h => simpa [syncDirFs, renamePath, hNe] using h
    simp [hDirS]
  · intro q hqSrc hqDst
    rw [hRecView q]
    have hDirQ : recDir q = fs0.durDir q := by
      cases hRecDir q with
      | inl h => simpa [syncDirFs, renamePath, hqDst, hqSrc, hClean.1 q] using h
      | inr h => simpa [syncDirFs, renamePath, hqDst, hqSrc, hClean.1 q] using h
    rw [hDirQ]
    unfold durableDisk
    cases hCur : fs0.durDir q with
    | none => rfl
    | some other =>
      obtain ⟨st, hSt⟩ := hClean.2.2 q other hCur
      have hRec := recInode_synced hRecIno hSt (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Syncing both `parentOf dst` and `parentOf src` under durable `(plat, mode)` preserves `CleanFs`. -/
theorem atomicRenameCrossDir_preserves_clean
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {fs0 : PosixFs} {src dst : Path}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0) :
    CleanFs
      (syncDirFs plat mode parentOf (parentOf src)
        (syncDirFs plat mode parentOf (parentOf dst) (renamePath fs0 src dst))) := by
  refine ⟨?_, hClean.2.1, ?_⟩
  · intro p
    by_cases hpD : p = dst
    · subst hpD; simp [syncDirFs, renamePath, hDur]
    · by_cases hpS : p = src
      · subst hpS; simp [syncDirFs, renamePath, hDur, hpD]
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p]
  · intro p i hDir
    by_cases hpD : p = dst
    · subst hpD
      simp [syncDirFs, renamePath, hDur, hClean.1 src] at hDir
      exact hClean.2.2 src i hDir
    · by_cases hpS : p = src
      · subst hpS
        simp [syncDirFs, renamePath, hDur, hpD] at hDir
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p] at hDir
        exact hClean.2.2 p i hDir

/-! ### 4. Mechanized Negative Counterexamples (Why Every Barrier & Contract Is Necessary) -/

/-- Counterexample 1: Omitting step 3 (`syncAll` before `rename`) breaks crash atomicity. -/
theorem omitting_syncAll_breaks_atomicWrite :
    ∃ (fs0 : PosixFs) (target tmp : Path) (ino : InodeId) (newBytes : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.inodes ino = none ∧
      tmp ≠ target ∧
      PosixCrash (renamePath (writeInode (createFile fs0 tmp ino) ino newBytes) tmp target) rec ∧
      ¬ AtomicWriteCrashSafe (durableDisk fs0) target tmp newBytes rec := by
  let oldBytes : Bytes := [1]
  let newBytes : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "target" then some 0 else none
    durDir := fun p => if p = "target" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean, false⟩ else none
  }
  let brokenFs := renamePath (writeInode (createFile fs0 "tmp" 1) 1 newBytes) "tmp" "target"
  let recInodes : InodeId → Option Bytes := fun i =>
    if i = 0 then some oldBytes else if i = 1 then some [] else none
  let recDir : Path → Option InodeId := brokenFs.volDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨fs0, "target", "tmp", 1, newBytes, recView, ?_, rfl, by decide, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean, false⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inr rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h1 : i = 1
    · subst h1
      simp [renamePath, writeInode, createFile, fs0, recInodes, InodeCrash, newBytes]
    · by_cases h0 : i = 0
      · subst h0
        simp [renamePath, writeInode, createFile, fs0, recInodes, InodeCrash]
      · simp [renamePath, writeInode, createFile, fs0, recInodes, h0, h1]
  · intro hSafe
    have hT := hSafe.1
    simp [recView, recDir, recInodes, brokenFs, renamePath, writeInode, createFile,
          durableDisk, fs0, oldBytes, newBytes] at hT

/-- Counterexample 2: Omitting step 6 (`syncDir` after `rename`) breaks post-return durability. -/
theorem omitting_syncDir_breaks_atomicWrite_durability :
    ∃ (parentOf : Path → Path) (fs0 : PosixFs) (target tmp : Path)
      (ino : InodeId) (newBytes : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.inodes ino = none ∧
      tmp ≠ target ∧
      parentOf tmp = parentOf target ∧
      PosixCrash (atomicWriteState .linux .full parentOf fs0 target tmp ino newBytes .renamed) rec ∧
      ¬ AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  let parentOf : Path → Path := fun _ => "/data"
  let oldBytes : Bytes := [1]
  let newBytes : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "/data/target" then some 0 else none
    durDir := fun p => if p = "/data/target" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean, false⟩ else none
  }
  let unsyncedDirFs := atomicWriteState .linux .full parentOf fs0 "/data/target" "/data/tmp" 1 newBytes .renamed
  let recInodes : InodeId → Option Bytes := fun i =>
    if i = 0 then some oldBytes else if i = 1 then some newBytes else none
  let recDir : Path → Option InodeId := unsyncedDirFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨parentOf, fs0, "/data/target", "/data/tmp", 1, newBytes, recView,
          ?_, rfl, by decide, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "/data/target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean, false⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h1 : i = 1
    · subst h1
      simp [atomicWriteState, renamePath, syncInode, modeDurableOn, writeInode, createFile,
            fs0, recInodes, InodeCrash]
    · by_cases h0 : i = 0
      · subst h0
        simp [atomicWriteState, renamePath, syncInode, writeInode, createFile,
              fs0, recInodes, InodeCrash]
      · simp [atomicWriteState, renamePath, syncInode, writeInode, createFile,
              fs0, recInodes, h0, h1]
  · intro hDur
    have hT := hDur.1
    simp [recView, recDir, recInodes, unsyncedDirFs, atomicWriteState, renamePath, syncInode,
          writeInode, createFile, fs0, oldBytes, newBytes] at hT

/-- Counterexample 3: Syncing the wrong directory (`otherDir ≠ parentOf target`) breaks durability. -/
theorem syncing_wrong_dir_breaks_atomicWrite_durability :
    ∃ (parentOf : Path → Path) (fs0 : PosixFs) (target tmp wrongDir : Path)
      (ino : InodeId) (newBytes : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.inodes ino = none ∧
      tmp ≠ target ∧
      parentOf tmp = parentOf target ∧
      wrongDir ≠ parentOf target ∧
      PosixCrash
        (syncDirFs .linux .full parentOf wrongDir
          (atomicWriteState .linux .full parentOf fs0 target tmp ino newBytes .renamed)) rec ∧
      ¬ AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  let parentOf : Path → Path := fun p => if p = "/other/x" then "/other" else "/data"
  let oldBytes : Bytes := [1]
  let newBytes : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "/data/target" then some 0 else none
    durDir := fun p => if p = "/data/target" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean, false⟩ else none
  }
  let wrongSyncFs :=
    syncDirFs .linux .full parentOf "/other"
      (atomicWriteState .linux .full parentOf fs0 "/data/target" "/data/tmp" 1 newBytes .renamed)
  let recInodes : InodeId → Option Bytes := fun i =>
    if i = 0 then some oldBytes else if i = 1 then some newBytes else none
  let recDir : Path → Option InodeId := wrongSyncFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨parentOf, fs0, "/data/target", "/data/tmp", "/other", 1, newBytes, recView,
          ?_, rfl, by decide, rfl, by decide, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "/data/target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean, false⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h1 : i = 1
    · subst h1
      simp [syncDirFs, atomicWriteState, renamePath, syncInode, modeDurableOn, writeInode,
            createFile, fs0, recInodes, InodeCrash]
    · by_cases h0 : i = 0
      · subst h0
        simp [syncDirFs, atomicWriteState, renamePath, syncInode, writeInode, createFile,
              fs0, recInodes, InodeCrash]
      · simp [syncDirFs, atomicWriteState, renamePath, syncInode, writeInode, createFile,
              fs0, recInodes, h0, h1]
  · intro hDur
    have hT := hDur.1
    have h1 : "/data/target" ≠ "/other/x" := by decide
    have h2 : "/data" ≠ "/other" := by decide
    have h3 : oldBytes ≠ newBytes := by decide
    simp only [recView, recDir, recInodes, wrongSyncFs, syncDirFs, modeDurableOn, parentOf,
               atomicWriteState, renamePath, syncInode, writeInode, createFile, fs0,
               h1, h2, Bool.true_and, decide_eq_true_eq, ↓reduceIte,
               Option.bind_some, Option.some.injEq] at hT
    exact h3 hT

/-- Counterexample 4: Creating a new WAL file without initial `syncDir` can lose it on crash. -/
theorem omitting_initial_syncDir_loses_new_wal :
    ∃ (fs0 : PosixFs) (wal : Path) (ino : InodeId) (payload : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.durDir wal = none ∧
      PosixCrash (syncInode .linux .full (appendInode (createFile fs0 wal ino) ino payload) ino) rec ∧
      rec wal = none := by
  let payload : Bytes := [42]
  let fs0 : PosixFs := emptyFs
  let walFs := syncInode .linux .full (appendInode (createFile fs0 "wal.log" 0) 0 payload) 0
  let recInodes : InodeId → Option Bytes := fun i => if i = 0 then some payload else none
  let recDir : Path → Option InodeId := walFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨fs0, "wal.log", 0, payload, recView, emptyFs_clean, rfl, ?_, ?_⟩
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h0 : i = 0
    · subst h0
      simp [syncInode, modeDurableOn, appendInode, createFile, fs0, emptyFs, recInodes, InodeCrash]
    · simp [syncInode, appendInode, createFile, fs0, emptyFs, recInodes, h0]
  · rfl

/-- Counterexample 5: Truncating a torn WAL tail without `syncAll` can restore the torn tail. -/
theorem omitting_syncAll_after_truncate_can_restore_torn_tail :
    ∃ (fs0 : PosixFs) (wal : Path) (ino : InodeId) (oldBytes : Bytes) (newLen : Nat) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.durDir wal = some ino ∧
      fs0.inodes ino = some ⟨oldBytes, oldBytes, .clean, false⟩ ∧
      PosixCrash (truncateInode fs0 ino newLen) rec ∧
      ¬ WalTruncateDurable (durableDisk fs0) wal oldBytes newLen rec := by
  let oldBytes : Bytes := [1, 2, 99]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "wal.log" then some 0 else none
    durDir := fun p => if p = "wal.log" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean, false⟩ else none
  }
  let truncFs := truncateInode fs0 0 2
  let recInodes : InodeId → Option Bytes := fun i => if i = 0 then some oldBytes else none
  let recDir : Path → Option InodeId := truncFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨fs0, "wal.log", 0, oldBytes, 2, recView, ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "wal.log"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean, false⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h0 : i = 0
    · subst h0
      simp [truncateInode, fs0, recInodes, InodeCrash, oldBytes]
    · simp [truncateInode, fs0, recInodes, h0]
  · intro hDur
    have hW := hDur.1
    have hNe : oldBytes ≠ oldBytes.take 2 := by decide
    simp only [recView, recDir, recInodes, truncFs, truncateInode, fs0, ↓reduceIte,
               Option.bind_some, Option.some.injEq] at hW
    exact hNe hW

/--
**Counterexample 6: Using `SyncMode.barrier` on macOS does NOT guarantee power-loss durability.**

Even when all 6 steps of `atomicWriteFile` run to `.done`, `SyncMode.barrier` on `.macos`
(`F_BARRIERFSYNC`) does not flush volatile drive caches, admitting a crash that reverts `target`.
-/
theorem barrier_on_macos_breaks_atomicWrite_durability :
    ∃ (parentOf : Path → Path) (fs0 : PosixFs) (target tmp : Path)
      (ino : InodeId) (newBytes : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.inodes ino = none ∧
      tmp ≠ target ∧
      parentOf tmp = parentOf target ∧
      PosixCrash (atomicWriteState .macos .barrier parentOf fs0 target tmp ino newBytes .done) rec ∧
      ¬ AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  let parentOf : Path → Path := fun _ => "/data"
  let oldBytes : Bytes := [1]
  let newBytes : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "/data/target" then some 0 else none
    durDir := fun p => if p = "/data/target" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean, false⟩ else none
  }
  let barrierFs := atomicWriteState .macos .barrier parentOf fs0 "/data/target" "/data/tmp" 1 newBytes .done
  let recInodes : InodeId → Option Bytes := fun i =>
    if i = 0 then some oldBytes else if i = 1 then some [] else none
  let recDir : Path → Option InodeId := barrierFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨parentOf, fs0, "/data/target", "/data/tmp", 1, newBytes, recView,
          ?_, rfl, by decide, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "/data/target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean, false⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h1 : i = 1
    · subst h1
      simp [atomicWriteState, syncDirFs, renamePath, syncInode, modeDurableOn, writeInode,
            createFile, fs0, recInodes, InodeCrash, newBytes]
    · by_cases h0 : i = 0
      · subst h0
        simp [atomicWriteState, syncDirFs, renamePath, syncInode, modeDurableOn, writeInode,
              createFile, fs0, recInodes, InodeCrash]
      · simp [atomicWriteState, syncDirFs, renamePath, syncInode, modeDurableOn, writeInode,
              createFile, fs0, recInodes, h0, h1]
  · intro hDur
    have hT := hDur.1
    have hNe : oldBytes ≠ newBytes := by decide
    simp only [recView, recDir, recInodes, barrierFs, atomicWriteState, syncDirFs, modeDurableOn,
               renamePath, syncInode, writeInode, createFile, fs0, Bool.false_and,
               Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.some.injEq] at hT
    exact hNe hT

/--
**Counterexample 7 (Linux `errseq_t`): Retrying `syncData`/`syncAll` after an `EIO` does NOT
recover durability.**

After `appendInode` followed by a failed sync (`failSyncInode`), even retrying `syncInode .linux .full`
still admits a crash that loses the appended bytes, violating `WalAppendDurable`.
-/
theorem retrying_sync_after_eio_loses_wal_write :
    ∃ (fs0 : PosixFs) (wal : Path) (ino : InodeId) (oldBytes appended : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.durDir wal = some ino ∧
      fs0.inodes ino = some ⟨oldBytes, oldBytes, .clean, false⟩ ∧
      PosixCrash
        (syncInode .linux .full (failSyncInode (appendInode fs0 ino appended) ino) ino) rec ∧
      ¬ WalAppendDurable (durableDisk fs0) wal oldBytes appended rec := by
  let oldBytes : Bytes := [1]
  let appended : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "wal.log" then some 0 else none
    durDir := fun p => if p = "wal.log" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean, false⟩ else none
  }
  let retriedFs := syncInode .linux .full (failSyncInode (appendInode fs0 0 appended) 0) 0
  let recInodes : InodeId → Option Bytes := fun i => if i = 0 then some oldBytes else none
  let recDir : Path → Option InodeId := retriedFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨fs0, "wal.log", 0, oldBytes, appended, recView, ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "wal.log"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean, false⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h0 : i = 0
    · subst h0
      simp [syncInode, modeDurableOn, failSyncInode, appendInode, fs0, recInodes, InodeCrash]
    · simp [syncInode, failSyncInode, appendInode, fs0, recInodes, h0]
  · intro hDur
    have hW := hDur.1
    have hNe : oldBytes ≠ oldBytes ++ appended := by decide
    simp only [recView, recDir, recInodes, retriedFs, syncInode, failSyncInode, appendInode,
               fs0, ↓reduceIte, Option.bind_some, Option.some.injEq] at hW
    exact hNe hW

end SyncFs.Spec
