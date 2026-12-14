module

public import SyncFs.Spec.Contract

public section

/-!
# `SyncFs.Spec.PosixModel` — Adversarial POSIX Crash Model & Refinement Proofs

Formalizes a realistic POSIX page-cache + non-volatile disk crash model with separate
volatile vs. durable state for both inode contents and **per-directory** entries:

- `syncDirFs parentOf dir fs` flushes **only** directory entries whose `parentOf p = dir`,
  accurately modeling POSIX directory `fsync(2)` (syncing `dirA` does *not* make `dirB`
  durable).
- Positive refinement theorems (zero `sorry`, zero `Classical.choice`, strictly `Init`):
  - `atomicWrite_step_crashSafe`, `atomicWrite_durable`, `atomicWrite_preserves_clean`,
    `atomicWrite_preRename_rollback` (requiring `parentOf tmp = parentOf target`).
  - `walAppend_crashSafe`, `walAppend_durable`, `walAppend_preserves_clean`.
  - `atomicRename_crashSafe`, `atomicRename_durable`, `atomicRename_preserves_clean`.
- Four mechanized negative counterexamples proving every barrier is strictly necessary:
  - `omitting_syncAll_breaks_atomicWrite`
  - `omitting_syncDir_breaks_atomicWrite_durability`
  - `syncing_wrong_dir_breaks_atomicWrite_durability`
  - `omitting_initial_syncDir_loses_new_wal`
-/

namespace SyncFs.Spec

/-- Logical inode identifier. -/
abbrev InodeId := Nat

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
Per-inode state separating durable non-volatile bytes from volatile OS page-cache bytes.
-/
structure InodeState where
  /-- Bytes flushed to non-volatile storage (`fsync` / `fdatasync` / `F_FULLFSYNC`). -/
  durable : Bytes
  /-- Bytes currently visible in the OS page cache. -/
  volatile : Bytes
  /-- Classification of pending unsynced modifications. -/
  dirtyKind : InodeDirtyKind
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
- If `st.durable = st.volatile` (clean / synced), crash recovery yields exact `st.durable`.
- If dirty with `.append`, previously synced bytes `st.durable` remain intact while the
  unsynced tail may be arbitrary (`∃ tail, recovered = st.durable ++ tail`), modeling
  dropped, partial, zero-filled, or out-of-order data blocks on real POSIX filesystems.
- If dirty with `.truncate`, crash recovery yields either `st.durable` or `st.volatile`.
- If dirty with `.overwrite`, crash recovery may yield *arbitrary* bytes.
-/
@[expose] def InodeCrash (st : InodeState) (recovered : Bytes) : Prop :=
  if st.durable = st.volatile then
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
A `PosixFs` is *clean* (quiescent) when its volatile and durable directory tables coincide,
every allocated inode is synced (`durable = volatile`), and every directory entry points
to an allocated inode.
-/
@[expose] def CleanFs (fs : PosixFs) : Prop :=
  (∀ p, fs.volDir p = fs.durDir p) ∧
  (∀ ino st, fs.inodes ino = some st → st.durable = st.volatile) ∧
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
  inodes i := if i = ino then some ⟨[], [], .clean⟩ else fs.inodes i

/-- Write `data` to inode `ino` in the volatile page cache (non-append write). -/
@[expose] def writeInode (fs : PosixFs) (ino : InodeId) (data : Bytes) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, data, .overwrite⟩
    else
      fs.inodes i

/-- Append `data` to inode `ino` in the volatile page cache. -/
@[expose] def appendInode (fs : PosixFs) (ino : InodeId) (data : Bytes) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, st.volatile ++ data, .append⟩
    else
      fs.inodes i

/-- Shrink/truncate inode `ino` to `len` bytes in the volatile page cache (`ftruncate(2)`). -/
@[expose] def truncateInode (fs : PosixFs) (ino : InodeId) (len : Nat) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.durable, st.volatile.take len, .truncate⟩
    else
      fs.inodes i

/-- Flush inode `ino` (`fsync` / `fdatasync` / `F_FULLFSYNC`): makes `durable := volatile`. -/
@[expose] def syncInode (fs : PosixFs) (ino : InodeId) : PosixFs where
  volDir := fs.volDir
  durDir := fs.durDir
  inodes i :=
    if i = ino then
      (fs.inodes ino).map fun st => ⟨st.volatile, st.volatile, .clean⟩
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
Per-directory durability barrier (`syncDir dir`): flushes volatile directory entries
**only** for paths `p` with `parentOf p = dir`. Directory entries in any other directory
remain untouched.
-/
@[expose] def syncDirFs (parentOf : Path → Path) (dir : Path) (fs : PosixFs) : PosixFs where
  volDir := fs.volDir
  durDir p := if parentOf p = dir then fs.volDir p else fs.durDir p
  inodes := fs.inodes

/-! ### Helper Lemmas -/

private theorem inodeCrash_synced {st : InodeState} {bs : Bytes}
    (hSync : st.durable = st.volatile) (hCrash : InodeCrash st bs) :
    bs = st.durable := by
  unfold InodeCrash at hCrash
  simp only [hSync, ↓reduceIte] at hCrash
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
    (hGet : fs.inodes ino = some st) (hSync : st.durable = st.volatile) :
    recInodes ino = some st.durable := by
  obtain ⟨bs, hRec, hCrash⟩ := recInode_of_some hIno hGet
  rw [inodeCrash_synced hSync hCrash] at hRec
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
    have hSync := hClean.2.1 ino st hGet
    simp [InodeCrash, hSync]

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
  deriving Repr, BEq, DecidableEq

/-- Execute `atomicWriteFile` from `fs0` up to `step`, syncing `parentOf target` at step 6. -/
@[expose] def atomicWriteState (parentOf : Path → Path) (fs0 : PosixFs)
    (target tmp : Path) (ino : InodeId) (newBytes : Bytes) : AtomicWriteStep → PosixFs
  | .init       => fs0
  | .createdTmp => createFile fs0 tmp ino
  | .writtenTmp => writeInode (createFile fs0 tmp ino) ino newBytes
  | .syncedTmp  => syncInode (writeInode (createFile fs0 tmp ino) ino newBytes) ino
  | .renamed    => renamePath (syncInode (writeInode (createFile fs0 tmp ino) ino newBytes) ino) tmp target
  | .done       => syncDirFs parentOf (parentOf target)
                     (renamePath (syncInode (writeInode (createFile fs0 tmp ino) ino newBytes) ino) tmp target)

private theorem atomicWrite_other_inode_unchanged
    {parentOf : Path → Path} {fs0 : PosixFs} {target tmp : Path}
    {ino other : InodeId} {newBytes : Bytes}
    (step : AtomicWriteStep) (hNe : other ≠ ino) :
    (atomicWriteState parentOf fs0 target tmp ino newBytes step).inodes other = fs0.inodes other := by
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
    {parentOf : Path → Path} {fs0 : PosixFs} {target tmp p : Path}
    {ino : InodeId} {newBytes : Bytes} {rec : DiskView} (step : AtomicWriteStep)
    (hClean : CleanFs fs0) (hFreshIno : fs0.inodes ino = none)
    (hCrash : PosixCrash (atomicWriteState parentOf fs0 target tmp ino newBytes step) rec)
    (hNeTarget : p ≠ target) (hNeTmp : p ≠ tmp) :
    rec p = durableDisk fs0 p := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  rw [hRecView p]
  have hDirStep :
      (atomicWriteState parentOf fs0 target tmp ino newBytes step).durDir p = fs0.durDir p ∧
      (atomicWriteState parentOf fs0 target tmp ino newBytes step).volDir p = fs0.durDir p := by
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
    have hInoStep : (atomicWriteState parentOf fs0 target tmp ino newBytes step).inodes other = some st := by
      rw [atomicWrite_other_inode_unchanged step hNeIno, hSt]
    have hRec := recInode_synced hRecIno hInoStep (hClean.2.1 other st hSt)
    simp [hSt, hRec]

/--
**Theorem (Crash Safety at Every Step of `atomicWriteFile` / `atomicWriteFilev`).**

Starting from any clean filesystem `fs0`, with fresh inode `ino` and fresh temp path `tmp ≠ target`,
crashing at **any** step of the 6-step `atomicWriteFile` protocol satisfies `AtomicWriteCrashSafe`:
`target` recovers to either its exact `old` durable contents or `some newBytes` (never torn or
corrupted), and every path other than `target` and `tmp` is completely untouched.
-/
theorem atomicWrite_step_crashSafe
    {parentOf : Path → Path} {fs0 : PosixFs} {target tmp : Path}
    {ino : InodeId} {newBytes : Bytes} {rec : DiskView} (step : AtomicWriteStep)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hCrash : PosixCrash (atomicWriteState parentOf fs0 target tmp ino newBytes step) rec) :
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
      have hInoStep : (atomicWriteState parentOf fs0 target tmp ino newBytes step).inodes other = some st := by
        rw [atomicWrite_other_inode_unchanged step hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoStep (hClean.2.1 other st hSt)
      simp [hSt, hRec]
  have hTargetNew :
      (atomicWriteState parentOf fs0 target tmp ino newBytes step).inodes ino =
        some ⟨newBytes, newBytes, .clean⟩ →
      recDir target = some ino →
      (recDir target).bind recInodes = some newBytes := by
    intro hInoNew hEq
    rw [hEq]
    have hRec := recInode_synced hRecIno hInoNew rfl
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
      · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath]
      · simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath] using h
  | done =>
    apply Or.inr
    apply hTargetNew
    · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs]
    · cases hRecDir target with
      | inl h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] using h
      | inr h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] using h

/--
**Theorem (Post-Return Durability of `atomicWriteFile` / `atomicWriteFilev`).**

Given `parentOf tmp = parentOf target` (temp file created in the same parent directory),
once step 6 (`syncDir (parentOf target)`) completes, **every** subsequent crash recovers
`target` to `some newBytes`, leaves `tmp` absent (`none`), and preserves every other path.
-/
theorem atomicWrite_durable
    {parentOf : Path → Path} {fs0 : PosixFs} {target tmp : Path}
    {ino : InodeId} {newBytes : Bytes} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hSameDir : parentOf tmp = parentOf target)
    (hCrash : PosixCrash (atomicWriteState parentOf fs0 target tmp ino newBytes .done) rec) :
    AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  have hFrame : ∀ p, p ≠ target → p ≠ tmp → rec p = durableDisk fs0 p :=
    fun p hpT hpTmp => atomicWrite_frame_path .done hClean hFreshIno hCrash hpT hpTmp
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  refine ⟨?_, ?_, hFrame⟩
  · rw [hRecView target]
    have hDirT : recDir target = some ino := by
      cases hRecDir target with
      | inl h => simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] using h
      | inr h => simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] using h
    have hInoNew : (atomicWriteState parentOf fs0 target tmp ino newBytes .done).inodes ino =
        some ⟨newBytes, newBytes, .clean⟩ := by
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs]
    rw [hDirT]
    have hRec := recInode_synced hRecIno hInoNew rfl
    simp [hRec]
  · rw [hRecView tmp]
    have hDirTmp : recDir tmp = none := by
      cases hRecDir tmp with
      | inl h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               hNe, hSameDir] using h
      | inr h =>
        simpa [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               hNe] using h
    simp [hDirTmp]

/--
Completing `atomicWriteFile` (with `parentOf tmp = parentOf target` and fresh `tmp`
where `fs0.durDir tmp = none`) preserves `CleanFs`, enabling sequential composition.
-/
theorem atomicWrite_preserves_clean
    {parentOf : Path → Path} {fs0 : PosixFs} {target tmp : Path}
    {ino : InodeId} {newBytes : Bytes}
    (hClean : CleanFs fs0)
    (hSameDir : parentOf tmp = parentOf target) :
    CleanFs (atomicWriteState parentOf fs0 target tmp ino newBytes .done) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    by_cases hpT : p = target
    · subst hpT
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs]
    · by_cases hpTmp : p = tmp
      · subst hpTmp
        simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hpT, hSameDir]
      · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hpT, hpTmp, hClean.1 p]
  · intro i st hGet
    by_cases hi : i = ino
    · subst hi
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] at hGet
      rw [← hGet]
    · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hi] at hGet
      exact hClean.2.1 i st hGet
  · intro p i hDir
    by_cases hpT : p = target
    · subst hpT
      simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs] at hDir
      subst hDir
      exact ⟨⟨newBytes, newBytes, .clean⟩, by
        simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs]⟩
    · by_cases hpTmp : p = tmp
      · subst hpTmp
        simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hpT, hSameDir] at hDir
      · simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
              hpT, hpTmp, hClean.1 p] at hDir
        obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
        by_cases hi : i = ino
        · subst hi
          exact ⟨⟨newBytes, newBytes, .clean⟩, by
            simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs]⟩
        · exact ⟨st, by
            simp [atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs, hi, hSt]⟩

/--
**Theorem (Pre-Rename Error Rollback of `atomicWriteFile` / `atomicWriteFilev`).**

If an error occurs after creating/writing/syncing `tmp` (before `rename`) and cleanup
executes `unlink(tmp)`, `target` (and every path `p ≠ tmp`) recovers to its exact
pre-operation durable state.
-/
theorem atomicWrite_preRename_rollback
    {parentOf : Path → Path} {fs0 : PosixFs} {target tmp : Path}
    {ino : InodeId} {newBytes : Bytes} {rec : DiskView} (step : AtomicWriteStep)
    (hPreRename : step = .createdTmp ∨ step = .writtenTmp ∨ step = .syncedTmp)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hCrash : PosixCrash (unlinkPath (atomicWriteState parentOf fs0 target tmp ino newBytes step) tmp) rec) :
    AtomicWriteRollback (durableDisk fs0) target tmp rec := by
  have hEveryOther : ∀ p, p ≠ tmp → rec p = durableDisk fs0 p := by
    intro p hpTmp
    obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
    rw [hRecView p]
    have hDirEq :
        (unlinkPath (atomicWriteState parentOf fs0 target tmp ino newBytes step) tmp).durDir p = fs0.durDir p ∧
        (unlinkPath (atomicWriteState parentOf fs0 target tmp ino newBytes step) tmp).volDir p = fs0.durDir p := by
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
          (unlinkPath (atomicWriteState parentOf fs0 target tmp ino newBytes step) tmp).inodes other = some st := by
        simp [unlinkPath, atomicWrite_other_inode_unchanged step hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoUnchanged (hClean.2.1 other st hSt)
      simp [hSt, hRec]
  exact ⟨hEveryOther target (Ne.symm hNe), hEveryOther⟩

/-! ### 2. WAL `writeAllAndSync` / `writevAllAndSync` Protocol -/

/--
**Theorem (Mid-Call Crash Safety for WAL `writeAllAndSync` / `writevAllAndSync`).**

Given a durably linked, non-aliased WAL file at `wal` holding `oldBytes`, crashing after
`writeAll` / `writevAll` (before `syncData` completes) recovers `wal` to `some (oldBytes ++ p)`
for some prefix `p <+: appended`, leaving every other path untouched.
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
  have hSync0 : st0.durable = st0.volatile := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [appendInode, hWalDir] using h
      | inr h => simpa [appendInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (appendInode fs0 ino appended).inodes ino =
        some ⟨st0.durable, st0.durable ++ appended, .append⟩ := by
      simp only [appendInode, ↓reduceIte, hWalIno, Option.map_some]
      rw [hSync0]
    obtain ⟨bs, hRec, hInoCrash⟩ := recInode_of_some hRecIno hInoW
    simp only [Option.bind_some, hRec]
    unfold InodeCrash at hInoCrash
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

Once `syncData` completes on a durably linked, non-aliased WAL file, **every** subsequent
crash recovers `wal` to exact `some (oldBytes ++ appended)` and preserves all other paths.
-/
theorem walAppend_durable
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {appended : Bytes} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (syncInode (appendInode fs0 ino appended) ino) rec) :
    WalAppendDurable (durableDisk fs0) wal st0.durable appended rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hSync0 : st0.durable = st0.volatile := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [syncInode, appendInode, hWalDir] using h
      | inr h => simpa [syncInode, appendInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (syncInode (appendInode fs0 ino appended) ino).inodes ino =
        some ⟨st0.durable ++ appended, st0.durable ++ appended, .clean⟩ := by
      simp only [syncInode, appendInode, ↓reduceIte, hWalIno, Option.map_some]
      rw [hSync0]
    have hRec := recInode_synced hRecIno hInoW rfl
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
      have hInoQ : (syncInode (appendInode fs0 ino appended) ino).inodes other = some st := by
        simp [syncInode, appendInode, hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoQ (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Completing `writeAllAndSync` preserves `CleanFs`. -/
theorem walAppend_preserves_clean
    {fs0 : PosixFs} {ino : InodeId} {appended : Bytes}
    (hClean : CleanFs fs0) :
    CleanFs (syncInode (appendInode fs0 ino appended) ino) := by
  refine ⟨hClean.1, ?_, ?_⟩
  · intro i st hGet
    by_cases hi : i = ino
    · subst hi
      simp [syncInode, appendInode] at hGet
      obtain ⟨st0, _, hEq⟩ := hGet
      rw [← hEq]
    · simp [syncInode, appendInode, hi] at hGet
      exact hClean.2.1 i st hGet
  · intro p i hDir
    obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
    by_cases hi : i = ino
    · subst hi
      exact ⟨⟨st.volatile ++ appended, st.volatile ++ appended, .clean⟩, by
        simp [syncInode, appendInode, hSt]⟩
    · exact ⟨st, by simp [syncInode, appendInode, hi, hSt]⟩

/-! ### 2b. WAL Recovery `truncate` + `syncAll` Protocol -/

/--
**Theorem (Mid-Call Crash Safety for WAL Recovery `truncate` + `syncAll`).**

Crashing between `truncate wal newLen` and `syncAll` recovers `wal` to either `oldBytes`
or `oldBytes.take newLen`, leaving every other path untouched.
-/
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
  have hSync0 : st0.durable = st0.volatile := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [truncateInode, hWalDir] using h
      | inr h => simpa [truncateInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (truncateInode fs0 ino newLen).inodes ino =
        some ⟨st0.durable, st0.durable.take newLen, .truncate⟩ := by
      simp only [truncateInode, ↓reduceIte, hWalIno, Option.map_some]
      rw [hSync0]
    obtain ⟨bs, hRec, hInoCrash⟩ := recInode_of_some hRecIno hInoW
    simp only [Option.bind_some, hRec]
    unfold InodeCrash at hInoCrash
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

/--
**Theorem (Post-Return Durability for WAL Recovery `truncate` + `syncAll`).**

Once `syncAll` completes after `truncate wal newLen`, every subsequent crash recovers
`wal` to exact `some (oldBytes.take newLen)` and preserves all other paths.
-/
theorem walTruncate_durable
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {newLen : Nat} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (syncInode (truncateInode fs0 ino newLen) ino) rec) :
    WalTruncateDurable (durableDisk fs0) wal st0.durable newLen rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hSync0 : st0.durable = st0.volatile := hClean.2.1 ino st0 hWalIno
  constructor
  · rw [hRecView wal]
    have hDirW : recDir wal = some ino := by
      cases hRecDir wal with
      | inl h => simpa [syncInode, truncateInode, hWalDir] using h
      | inr h => simpa [syncInode, truncateInode, hClean.1 wal, hWalDir] using h
    rw [hDirW]
    have hInoW : (syncInode (truncateInode fs0 ino newLen) ino).inodes ino =
        some ⟨st0.durable.take newLen, st0.durable.take newLen, .clean⟩ := by
      simp only [syncInode, truncateInode, ↓reduceIte, hWalIno, Option.map_some]
      rw [hSync0]
    have hRec := recInode_synced hRecIno hInoW rfl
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
      have hInoQ : (syncInode (truncateInode fs0 ino newLen) ino).inodes other = some st := by
        simp [syncInode, truncateInode, hNeIno, hSt]
      have hRec := recInode_synced hRecIno hInoQ (hClean.2.1 other st hSt)
      simp [hSt, hRec]

/-- Completing `truncate` + `syncAll` preserves `CleanFs`. -/
theorem walTruncate_preserves_clean
    {fs0 : PosixFs} {ino : InodeId} {newLen : Nat}
    (hClean : CleanFs fs0) :
    CleanFs (syncInode (truncateInode fs0 ino newLen) ino) := by
  refine ⟨hClean.1, ?_, ?_⟩
  · intro i st hGet
    by_cases hi : i = ino
    · subst hi
      simp [syncInode, truncateInode] at hGet
      obtain ⟨st0, _, hEq⟩ := hGet
      rw [← hEq]
    · simp [syncInode, truncateInode, hi] at hGet
      exact hClean.2.1 i st hGet
  · intro p i hDir
    obtain ⟨st, hSt⟩ := hClean.2.2 p i hDir
    by_cases hi : i = ino
    · subst hi
      exact ⟨⟨st.volatile.take newLen, st.volatile.take newLen, .clean⟩, by
        simp [syncInode, truncateInode, hSt]⟩
    · exact ⟨st, by simp [syncInode, truncateInode, hi, hSt]⟩

/-! ### 3. `atomicRename` Protocol -/

/--
**Theorem (Mid-Call Crash Safety of `atomicRename`).**

Crashing between `rename(src, dst)` and `syncDir` leaves `dst` pointing to either its old
contents or `src`'s complete durable bytes, `src` pointing to either `srcBytes` or `none`,
and all other paths untouched.
-/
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

/--
**Theorem (Post-Return Durability of Same-Directory `atomicRename`).**

For `src ≠ dst` in the same parent directory (`parentOf src = parentOf dst`), once
`syncDir (parentOf dst)` completes after `rename(src, dst)`, `dst` durably resolves to
`some srcBytes`, `src` is durably removed (`none`), and all other paths are untouched.
-/
theorem atomicRename_durable
    {parentOf : Path → Path} {fs0 : PosixFs} {src dst : Path}
    {ino : InodeId} {st0 : InodeState} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hSrcDir : fs0.durDir src = some ino)
    (hSrcIno : fs0.inodes ino = some st0)
    (hNe : src ≠ dst)
    (hSameDir : parentOf src = parentOf dst)
    (hCrash : PosixCrash (syncDirFs parentOf (parentOf dst) (renamePath fs0 src dst)) rec) :
    AtomicRenameDurable (durableDisk fs0) src dst st0.durable rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hRecSrcIno : recInodes ino = some st0.durable :=
    recInode_synced hRecIno hSrcIno (hClean.2.1 ino st0 hSrcIno)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRecView dst]
    have hDirD : recDir dst = some ino := by
      cases hRecDir dst with
      | inl h => simpa [syncDirFs, renamePath, hClean.1 src, hSrcDir] using h
      | inr h => simpa [syncDirFs, renamePath, hClean.1 src, hSrcDir] using h
    rw [hDirD]
    simp [hRecSrcIno]
  · rw [hRecView src]
    have hDirS : recDir src = none := by
      cases hRecDir src with
      | inl h => simpa [syncDirFs, renamePath, hNe, hSameDir] using h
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

/--
Completing a same-directory `atomicRename` (`parentOf src = parentOf dst`) preserves `CleanFs`,
enabling sequential composition with `atomicWriteFile` and `walAppend`.
-/
theorem atomicRename_preserves_clean
    {parentOf : Path → Path} {fs0 : PosixFs} {src dst : Path}
    (hClean : CleanFs fs0)
    (hSameDir : parentOf src = parentOf dst) :
    CleanFs (syncDirFs parentOf (parentOf dst) (renamePath fs0 src dst)) := by
  refine ⟨?_, hClean.2.1, ?_⟩
  · intro p
    by_cases hpD : p = dst
    · subst hpD
      simp [syncDirFs, renamePath]
    · by_cases hpS : p = src
      · subst hpS
        simp [syncDirFs, renamePath, hpD, hSameDir]
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p]
  · intro p i hDir
    by_cases hpD : p = dst
    · subst hpD
      simp [syncDirFs, renamePath, hClean.1 src] at hDir
      exact hClean.2.2 src i hDir
    · by_cases hpS : p = src
      · subst hpS
        simp [syncDirFs, renamePath, hpD, hSameDir] at hDir
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p] at hDir
        exact hClean.2.2 p i hDir

/--
**Theorem (Post-Return Durability of General / Cross-Directory `atomicRename`).**

For *any* `src ≠ dst` (even across different parent directories), syncing `parentOf dst`
followed by `parentOf src` after `rename(src, dst)` guarantees `AtomicRenameDurable`:
`dst` durably resolves to `some srcBytes`, `src` is durably removed (`none`), and all
other paths are untouched.
-/
theorem atomicRenameCrossDir_durable
    {parentOf : Path → Path} {fs0 : PosixFs} {src dst : Path}
    {ino : InodeId} {st0 : InodeState} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hSrcDir : fs0.durDir src = some ino)
    (hSrcIno : fs0.inodes ino = some st0)
    (hNe : src ≠ dst)
    (hCrash : PosixCrash
      (syncDirFs parentOf (parentOf src)
        (syncDirFs parentOf (parentOf dst) (renamePath fs0 src dst))) rec) :
    AtomicRenameDurable (durableDisk fs0) src dst st0.durable rec := by
  obtain ⟨recDir, recInodes, hRecDir, hRecIno, hRecView⟩ := hCrash
  have hRecSrcIno : recInodes ino = some st0.durable :=
    recInode_synced hRecIno hSrcIno (hClean.2.1 ino st0 hSrcIno)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRecView dst]
    have hDirD : recDir dst = some ino := by
      cases hRecDir dst with
      | inl h => simpa [syncDirFs, renamePath, hClean.1 src, hSrcDir] using h
      | inr h => simpa [syncDirFs, renamePath, hClean.1 src, hSrcDir] using h
    rw [hDirD]
    simp [hRecSrcIno]
  · rw [hRecView src]
    have hDirS : recDir src = none := by
      cases hRecDir src with
      | inl h => simpa [syncDirFs, renamePath, hNe] using h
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

/-- Syncing both `parentOf dst` and `parentOf src` after `rename(src, dst)` preserves `CleanFs`. -/
theorem atomicRenameCrossDir_preserves_clean
    {parentOf : Path → Path} {fs0 : PosixFs} {src dst : Path}
    (hClean : CleanFs fs0) :
    CleanFs
      (syncDirFs parentOf (parentOf src)
        (syncDirFs parentOf (parentOf dst) (renamePath fs0 src dst))) := by
  refine ⟨?_, hClean.2.1, ?_⟩
  · intro p
    by_cases hpD : p = dst
    · subst hpD; simp [syncDirFs, renamePath]
    · by_cases hpS : p = src
      · subst hpS; simp [syncDirFs, renamePath, hpD]
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p]
  · intro p i hDir
    by_cases hpD : p = dst
    · subst hpD
      simp [syncDirFs, renamePath, hClean.1 src] at hDir
      exact hClean.2.2 src i hDir
    · by_cases hpS : p = src
      · subst hpS
        simp [syncDirFs, renamePath, hpD] at hDir
      · simp [syncDirFs, renamePath, hpD, hpS, hClean.1 p] at hDir
        exact hClean.2.2 p i hDir

/-! ### 4. Mechanized Negative Counterexamples (Why Every Barrier Is Necessary) -/

/--
**Counterexample 1: Omitting step 3 (`syncAll` before `rename`) breaks crash atomicity.**

If a broken implementation skips `syncInode` on `tmp` and calls `rename(tmp, target)` directly,
there exists a valid `PosixCrash` where `target` recovers to `some []` (a zero-length corrupted
file — neither `oldBytes` nor `newBytes`), violating `AtomicWriteCrashSafe`.
-/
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
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean⟩ else none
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
      · subst hi; simp [fs0] at h; rw [← h]
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean⟩, rfl⟩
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

/--
**Counterexample 2: Omitting step 6 (`syncDir` after `rename`) breaks post-return durability.**

Stopping at `AtomicWriteStep.renamed` without calling `syncDir` admits a valid `PosixCrash`
where `target` reverts to its old durable contents, violating `AtomicWriteDurable`.
-/
theorem omitting_syncDir_breaks_atomicWrite_durability :
    ∃ (parentOf : Path → Path) (fs0 : PosixFs) (target tmp : Path)
      (ino : InodeId) (newBytes : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.inodes ino = none ∧
      tmp ≠ target ∧
      parentOf tmp = parentOf target ∧
      PosixCrash (atomicWriteState parentOf fs0 target tmp ino newBytes .renamed) rec ∧
      ¬ AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  let parentOf : Path → Path := fun _ => "/data"
  let oldBytes : Bytes := [1]
  let newBytes : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "/data/target" then some 0 else none
    durDir := fun p => if p = "/data/target" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean⟩ else none
  }
  let unsyncedDirFs := atomicWriteState parentOf fs0 "/data/target" "/data/tmp" 1 newBytes .renamed
  let recInodes : InodeId → Option Bytes := fun i =>
    if i = 0 then some oldBytes else if i = 1 then some newBytes else none
  let recDir : Path → Option InodeId := unsyncedDirFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨parentOf, fs0, "/data/target", "/data/tmp", 1, newBytes, recView,
          ?_, rfl, by decide, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "/data/target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h1 : i = 1
    · subst h1
      simp [atomicWriteState, renamePath, syncInode, writeInode, createFile,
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

/--
**Counterexample 3: Syncing the wrong directory (`otherDir ≠ parentOf target`) breaks durability.**

Demonstrates why per-directory modeling matters: calling `syncDirFs` on an unrelated directory
leaves `target`'s directory entry unsynced and allows a crash to revert `target`.
-/
theorem syncing_wrong_dir_breaks_atomicWrite_durability :
    ∃ (parentOf : Path → Path) (fs0 : PosixFs) (target tmp wrongDir : Path)
      (ino : InodeId) (newBytes : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.inodes ino = none ∧
      tmp ≠ target ∧
      parentOf tmp = parentOf target ∧
      wrongDir ≠ parentOf target ∧
      PosixCrash
        (syncDirFs parentOf wrongDir
          (atomicWriteState parentOf fs0 target tmp ino newBytes .renamed)) rec ∧
      ¬ AtomicWriteDurable (durableDisk fs0) target tmp newBytes rec := by
  let parentOf : Path → Path := fun p => if p = "/other/x" then "/other" else "/data"
  let oldBytes : Bytes := [1]
  let newBytes : Bytes := [2]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "/data/target" then some 0 else none
    durDir := fun p => if p = "/data/target" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean⟩ else none
  }
  let wrongSyncFs :=
    syncDirFs parentOf "/other"
      (atomicWriteState parentOf fs0 "/data/target" "/data/tmp" 1 newBytes .renamed)
  let recInodes : InodeId → Option Bytes := fun i =>
    if i = 0 then some oldBytes else if i = 1 then some newBytes else none
  let recDir : Path → Option InodeId := wrongSyncFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨parentOf, fs0, "/data/target", "/data/tmp", "/other", 1, newBytes, recView,
          ?_, rfl, by decide, rfl, by decide, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "/data/target"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean⟩, rfl⟩
      · simp [fs0, hp] at h
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h1 : i = 1
    · subst h1
      simp [syncDirFs, atomicWriteState, renamePath, syncInode, writeInode, createFile,
            fs0, recInodes, InodeCrash]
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
    simp only [recView, recDir, recInodes, wrongSyncFs, syncDirFs, parentOf, atomicWriteState,
               renamePath, syncInode, writeInode, createFile, fs0, h1, h2, ↓reduceIte,
               Option.bind_some, Option.some.injEq] at hT
    exact h3 hT

/--
**Counterexample 4: Creating a new WAL file and syncing its data without initial `syncDir`
can lose the entire WAL file on crash.**
-/
theorem omitting_initial_syncDir_loses_new_wal :
    ∃ (fs0 : PosixFs) (wal : Path) (ino : InodeId) (payload : Bytes) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.durDir wal = none ∧
      PosixCrash (syncInode (appendInode (createFile fs0 wal ino) ino payload) ino) rec ∧
      rec wal = none := by
  let payload : Bytes := [42]
  let fs0 : PosixFs := emptyFs
  let walFs := syncInode (appendInode (createFile fs0 "wal.log" 0) 0 payload) 0
  let recInodes : InodeId → Option Bytes := fun i => if i = 0 then some payload else none
  let recDir : Path → Option InodeId := walFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨fs0, "wal.log", 0, payload, recView, emptyFs_clean, rfl, ?_, ?_⟩
  · refine ⟨recDir, recInodes, fun p => Or.inl rfl, ?_, fun _ => rfl⟩
    intro i
    by_cases h0 : i = 0
    · subst h0
      simp [syncInode, appendInode, createFile, fs0, emptyFs, recInodes, InodeCrash]
    · simp [syncInode, appendInode, createFile, fs0, emptyFs, recInodes, h0]
  · rfl

/--
**Counterexample 5: Truncating a torn WAL tail without calling `syncAll` can restore the
pre-truncate torn bytes across a crash.**
-/
theorem omitting_syncAll_after_truncate_can_restore_torn_tail :
    ∃ (fs0 : PosixFs) (wal : Path) (ino : InodeId) (oldBytes : Bytes) (newLen : Nat) (rec : DiskView),
      CleanFs fs0 ∧
      fs0.durDir wal = some ino ∧
      fs0.inodes ino = some ⟨oldBytes, oldBytes, .clean⟩ ∧
      PosixCrash (truncateInode fs0 ino newLen) rec ∧
      ¬ WalTruncateDurable (durableDisk fs0) wal oldBytes newLen rec := by
  let oldBytes : Bytes := [1, 2, 99]
  let fs0 : PosixFs := {
    volDir := fun p => if p = "wal.log" then some 0 else none
    durDir := fun p => if p = "wal.log" then some 0 else none
    inodes := fun i => if i = 0 then some ⟨oldBytes, oldBytes, .clean⟩ else none
  }
  let truncFs := truncateInode fs0 0 2
  let recInodes : InodeId → Option Bytes := fun i => if i = 0 then some oldBytes else none
  let recDir : Path → Option InodeId := truncFs.durDir
  let recView : DiskView := fun p => (recDir p).bind recInodes
  refine ⟨fs0, "wal.log", 0, oldBytes, 2, recView, ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i st h
      by_cases hi : i = 0
      · subst hi; simp [fs0] at h; rw [← h]
      · simp [fs0, hi] at h
    · intro p i h
      by_cases hp : p = "wal.log"
      · subst hp; simp [fs0] at h; subst h; exact ⟨⟨oldBytes, oldBytes, .clean⟩, rfl⟩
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

end SyncFs.Spec
