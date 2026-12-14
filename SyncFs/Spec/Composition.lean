module

public import SyncFs.Spec.Contract
public import SyncFs.Spec.PosixModel
public import SyncFs.Spec.Chunking

public section

/-!
# `SyncFs.Spec.Composition` — End-to-End Composition of Vectored `writev` & Multi-Step Crash Refinement

Composes `SyncFs.Spec.Chunking` (`WritevAllTrace`) with `SyncFs.Spec.PosixModel` (explicit
`Platform`, `SyncFs.SyncMode`, per-directory `syncDirFs`, and `errseq_t` `ioError` tracking)
and `SyncFs.Spec.Contract`:

1. `atomicWriteFilev_crashSafe` / `atomicWriteFilev_durable` (conditioned on `modeDurableOn plat mode = true`).
2. `writevAllAndSync_midWrite_crashSafe` / `writevAllAndSync_durable`.
3. Multi-step `SyncTrace` refinement capstone (`syncTrace_refines_abstract`) across
   `atomicWriteFilev`, `writevAllAndSync`, `walTruncate`, and general (same- or cross-directory)
   `atomicRename`, with constructive 4-step non-vacuity witness `syncTrace_nonvacuous`.
-/

namespace SyncFs.Spec

/-! ### 1. Vectored `atomicWriteFilev` Composition -/

/-- Crash safety at every step of `atomicWriteFilev` under a durable `(plat, mode)`. -/
theorem atomicWriteFilev_crashSafe
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {maxIov maxBytes : Nat} {fs0 : PosixFs} {target tmp : Path} {ino : InodeId}
    {chunks : List Bytes} {emitted : Bytes} {rec : DiskView}
    (step : AtomicWriteStep)
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hVec : WritevAllTrace maxIov maxBytes chunks emitted)
    (hCrash : PosixCrash (atomicWriteState plat mode parentOf fs0 target tmp ino emitted step) rec) :
    AtomicWriteCrashSafe (durableDisk fs0) target tmp chunks.flatten rec := by
  have hEq : emitted = chunks.flatten := writevAllTrace_exact hVec
  subst hEq
  exact atomicWrite_step_crashSafe step hDur hClean hFreshIno hNe hCrash

/-- Post-return durability of `atomicWriteFilev` under a durable `(plat, mode)`. -/
theorem atomicWriteFilev_durable
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {maxIov maxBytes : Nat} {fs0 : PosixFs} {target tmp : Path} {ino : InodeId}
    {chunks : List Bytes} {emitted : Bytes} {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hFreshIno : fs0.inodes ino = none)
    (hNe : tmp ≠ target)
    (hSameDir : parentOf tmp = parentOf target)
    (hVec : WritevAllTrace maxIov maxBytes chunks emitted)
    (hCrash : PosixCrash (atomicWriteState plat mode parentOf fs0 target tmp ino emitted .done) rec) :
    AtomicWriteDurable (durableDisk fs0) target tmp chunks.flatten rec := by
  have hEq : emitted = chunks.flatten := writevAllTrace_exact hVec
  subst hEq
  exact atomicWrite_durable hDur hClean hFreshIno hNe hSameDir hCrash

/-! ### 2. Vectored WAL `writevAllAndSync` Composition -/

/-- Mid-write crash safety across partial `writev` batches (previously synced bytes stay intact). -/
theorem writevAllAndSync_midWrite_crashSafe
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {emittedPrefix : Bytes} {rec : DiskView}
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hCrash : PosixCrash (appendInode fs0 ino emittedPrefix) rec) :
    WalAppendCrashSafe (durableDisk fs0) wal st0.durable rec :=
  walAppend_crashSafe hClean hWalDir hWalIno hNoAlias hCrash

/-- Post-return durability of `writevAllAndSync` under a durable `(plat, mode)`. -/
theorem writevAllAndSync_durable
    {plat : Platform} {mode : SyncFs.SyncMode} {maxIov maxBytes : Nat}
    {fs0 : PosixFs} {wal : Path} {ino : InodeId} {st0 : InodeState}
    {chunks : List Bytes} {emitted : Bytes} {rec : DiskView}
    (hDur : modeDurableOn plat mode = true)
    (hClean : CleanFs fs0)
    (hWalDir : fs0.durDir wal = some ino)
    (hWalIno : fs0.inodes ino = some st0)
    (hNoAlias : ∀ q, q ≠ wal → fs0.durDir q ≠ some ino)
    (hVec : WritevAllTrace maxIov maxBytes chunks emitted)
    (hCrash : PosixCrash (syncInode plat mode (appendInode fs0 ino emitted) ino) rec) :
    WalAppendDurable (durableDisk fs0) wal st0.durable chunks.flatten rec := by
  have hEq : emitted = chunks.flatten := writevAllTrace_exact hVec
  subst hEq
  exact walAppend_durable hDur hClean hWalDir hWalIno hNoAlias hCrash

/-! ### 3. Multi-Step Workload Trace Refinement Capstone -/

/-- Pure abstract disk update: set `target := some bs`. -/
@[expose] def diskSet (d : DiskView) (target : Path) (bs : Bytes) : DiskView :=
  fun p => if p = target then some bs else d p

/-- Pure abstract disk update: append `bs` to existing file `wal`. -/
@[expose] def diskAppend (d : DiskView) (wal : Path) (bs : Bytes) : DiskView :=
  fun p => if p = wal then (d wal).map (· ++ bs) else d p

/-- Pure abstract disk update: truncate existing file `wal` to `newLen` bytes. -/
@[expose] def diskTruncate (d : DiskView) (wal : Path) (newLen : Nat) : DiskView :=
  fun p => if p = wal then (d wal).map (·.take newLen) else d p

/-- Pure abstract disk update: rename `src` to `dst` (`dst := d src`, `src := none`). -/
@[expose] def diskRename (d : DiskView) (src dst : Path) : DiskView :=
  fun p => if p = dst then d src else if p = src then none else d p

/--
Multi-step execution relation `SyncTrace plat mode parentOf maxIov maxBytes fs0 fsFinal abs0 absFinal`:
links an arbitrary sequence of `atomicWriteFilev`, `writevAllAndSync`, `walTruncate`, and
`atomicRename` (same- or cross-directory) operations in `PosixFs` to the corresponding pure
`DiskView` state machine, conditioned on `modeDurableOn plat mode = true`.
-/
inductive SyncTrace (plat : Platform) (mode : SyncFs.SyncMode)
    (parentOf : Path → Path) (maxIov maxBytes : Nat) :
    PosixFs → PosixFs → DiskView → DiskView → Prop where
  | refl {fs : PosixFs} {abs : DiskView} :
      CleanFs fs →
      (∀ p, durableDisk fs p = abs p) →
      SyncTrace plat mode parentOf maxIov maxBytes fs fs abs abs
  | stepAtomicWritev {fs0 fs1 : PosixFs} {abs0 abs1 : DiskView}
      {target tmp : Path} {ino : InodeId} {chunks : List Bytes} {emitted : Bytes} :
      SyncTrace plat mode parentOf maxIov maxBytes fs0 fs1 abs0 abs1 →
      modeDurableOn plat mode = true →
      fs1.inodes ino = none →
      fs1.durDir tmp = none →
      tmp ≠ target →
      parentOf tmp = parentOf target →
      WritevAllTrace maxIov maxBytes chunks emitted →
      SyncTrace plat mode parentOf maxIov maxBytes
        fs0 (atomicWriteState plat mode parentOf fs1 target tmp ino emitted .done)
        abs0 (diskSet abs1 target chunks.flatten)
  | stepWalAppendv {fs0 fs1 : PosixFs} {abs0 abs1 : DiskView}
      {wal : Path} {ino : InodeId} {st : InodeState}
      {chunks : List Bytes} {emitted : Bytes} :
      SyncTrace plat mode parentOf maxIov maxBytes fs0 fs1 abs0 abs1 →
      modeDurableOn plat mode = true →
      fs1.durDir wal = some ino →
      fs1.inodes ino = some st →
      (∀ q, q ≠ wal → fs1.durDir q ≠ some ino) →
      WritevAllTrace maxIov maxBytes chunks emitted →
      SyncTrace plat mode parentOf maxIov maxBytes
        fs0 (syncInode plat mode (appendInode fs1 ino emitted) ino)
        abs0 (diskAppend abs1 wal chunks.flatten)
  | stepWalTruncate {fs0 fs1 : PosixFs} {abs0 abs1 : DiskView}
      {wal : Path} {ino : InodeId} {st : InodeState} {newLen : Nat} :
      SyncTrace plat mode parentOf maxIov maxBytes fs0 fs1 abs0 abs1 →
      modeDurableOn plat mode = true →
      fs1.durDir wal = some ino →
      fs1.inodes ino = some st →
      (∀ q, q ≠ wal → fs1.durDir q ≠ some ino) →
      SyncTrace plat mode parentOf maxIov maxBytes
        fs0 (syncInode plat mode (truncateInode fs1 ino newLen) ino)
        abs0 (diskTruncate abs1 wal newLen)
  | stepAtomicRename {fs0 fs1 : PosixFs} {abs0 abs1 : DiskView}
      {src dst : Path} {ino : InodeId} {st : InodeState} :
      SyncTrace plat mode parentOf maxIov maxBytes fs0 fs1 abs0 abs1 →
      modeDurableOn plat mode = true →
      fs1.durDir src = some ino →
      fs1.inodes ino = some st →
      src ≠ dst →
      SyncTrace plat mode parentOf maxIov maxBytes
        fs0 (syncDirFs plat mode parentOf (parentOf src)
              (syncDirFs plat mode parentOf (parentOf dst) (renamePath fs1 src dst)))
        abs0 (diskRename abs1 src dst)

/--
**Capstone Theorem (Multi-Step Crash Refinement of `SyncTrace`).**

After *any* finite sequence of durable `atomicWriteFilev`, `writevAllAndSync`, `walTruncate`,
and `atomicRename` operations:
1. `CleanFs fsFinal` is preserved (healthy, unpoisoned, synced), and
2. **Every** subsequent crash `PosixCrash fsFinal rec` recovers the exact pure abstract
   `DiskView` (`∀ p, rec p = absFinal p`).
-/
theorem syncTrace_refines_abstract
    {plat : Platform} {mode : SyncFs.SyncMode} {parentOf : Path → Path}
    {maxIov maxBytes : Nat} {fs0 fsFinal : PosixFs} {abs0 absFinal : DiskView}
    (hTrace : SyncTrace plat mode parentOf maxIov maxBytes fs0 fsFinal abs0 absFinal) :
    CleanFs fsFinal ∧ (∀ rec, PosixCrash fsFinal rec → ∀ p, rec p = absFinal p) := by
  induction hTrace with
  | refl hClean hMatch =>
    refine ⟨hClean, fun rec hCrash p => ?_⟩
    rw [cleanFs_crash_eq hClean hCrash p, hMatch p]
  | @stepAtomicWritev fs1 _ abs1 target tmp ino chunks emitted _
      hDur hFreshIno hFreshTmp hNe hSameDir hVec ih =>
    obtain ⟨hClean1, hRec1⟩ := ih
    have hClean2 := atomicWrite_preserves_clean (plat := plat) (mode := mode)
      (parentOf := parentOf) (target := target) (tmp := tmp) (ino := ino)
      (newBytes := emitted) hDur hClean1 hSameDir
    have hAbs1 : ∀ p, durableDisk fs1 p = abs1 p :=
      fun p => hRec1 (durableDisk fs1) (cleanFs_crash_exists hClean1) p
    refine ⟨hClean2, fun rec hCrash p => ?_⟩
    obtain ⟨hT, hTmp, hFrame⟩ :=
      atomicWriteFilev_durable hDur hClean1 hFreshIno hNe hSameDir hVec hCrash
    unfold diskSet
    by_cases hpT : p = target
    · subst hpT; simpa using hT
    · by_cases hpTmp : p = tmp
      · subst hpTmp
        simp only [hpT, ↓reduceIte]
        rw [hTmp, ← hAbs1 p]
        simp [durableDisk, hFreshTmp]
      · simp only [hpT, ↓reduceIte]
        rw [hFrame p hpT hpTmp, hAbs1 p]
  | @stepWalAppendv fs1 _ abs1 wal ino st chunks emitted _
      hDur hWalDir hWalIno hNoAlias hVec ih =>
    obtain ⟨hClean1, hRec1⟩ := ih
    have hClean2 := walAppend_preserves_clean (plat := plat) (mode := mode)
      (ino := ino) (appended := emitted) hDur hClean1
    have hAbs1 : ∀ p, durableDisk fs1 p = abs1 p :=
      fun p => hRec1 (durableDisk fs1) (cleanFs_crash_exists hClean1) p
    refine ⟨hClean2, fun rec hCrash p => ?_⟩
    obtain ⟨hW, hFrame⟩ :=
      writevAllAndSync_durable hDur hClean1 hWalDir hWalIno hNoAlias hVec hCrash
    unfold diskAppend
    by_cases hpW : p = wal
    · subst hpW
      simp only [↓reduceIte]
      rw [hW, ← hAbs1 p]
      simp [durableDisk, hWalDir, hWalIno]
    · simp only [hpW, ↓reduceIte]
      rw [hFrame p hpW, hAbs1 p]
  | @stepWalTruncate fs1 _ abs1 wal ino st newLen _
      hDur hWalDir hWalIno hNoAlias ih =>
    obtain ⟨hClean1, hRec1⟩ := ih
    have hClean2 := walTruncate_preserves_clean (plat := plat) (mode := mode)
      (ino := ino) (newLen := newLen) hDur hClean1
    have hAbs1 : ∀ p, durableDisk fs1 p = abs1 p :=
      fun p => hRec1 (durableDisk fs1) (cleanFs_crash_exists hClean1) p
    refine ⟨hClean2, fun rec hCrash p => ?_⟩
    obtain ⟨hW, hFrame⟩ :=
      walTruncate_durable hDur hClean1 hWalDir hWalIno hNoAlias hCrash
    unfold diskTruncate
    by_cases hpW : p = wal
    · subst hpW
      simp only [↓reduceIte]
      rw [hW, ← hAbs1 p]
      simp [durableDisk, hWalDir, hWalIno]
    · simp only [hpW, ↓reduceIte]
      rw [hFrame p hpW, hAbs1 p]
  | @stepAtomicRename fs1 _ abs1 src dst ino st _
      hDur hSrcDir hSrcIno hNe ih =>
    obtain ⟨hClean1, hRec1⟩ := ih
    have hClean2 := atomicRenameCrossDir_preserves_clean (plat := plat) (mode := mode)
      (parentOf := parentOf) (src := src) (dst := dst) hDur hClean1
    have hAbs1 : ∀ p, durableDisk fs1 p = abs1 p :=
      fun p => hRec1 (durableDisk fs1) (cleanFs_crash_exists hClean1) p
    refine ⟨hClean2, fun rec hCrash p => ?_⟩
    obtain ⟨hD, hS, hFrame⟩ :=
      atomicRenameCrossDir_durable hDur hClean1 hSrcDir hSrcIno hNe hCrash
    unfold diskRename
    by_cases hpD : p = dst
    · subst hpD
      simp only [↓reduceIte]
      rw [hD, ← hAbs1 src]
      simp [durableDisk, hSrcDir, hSrcIno]
    · by_cases hpS : p = src
      · subst hpS
        simp only [hpD, ↓reduceIte]
        exact hS
      · simp only [hpD, hpS, ↓reduceIte]
        rw [hFrame p hpS hpD, hAbs1 p]

/--
**Non-Vacuity Witness:** Constructively inhabits a full 4-step `SyncTrace` under
`(plat, SyncMode.full)` (`atomicWriteFilev` → `atomicRename` → `writevAllAndSync` → `walTruncate`)
starting from `emptyFs` on *any* platform `plat`.
-/
theorem syncTrace_nonvacuous (plat : Platform) :
    ∃ (fsFinal : PosixFs) (absFinal : DiskView),
      SyncTrace plat .full (fun _ => "/data") 64 1024 emptyFs fsFinal (fun _ => none) absFinal ∧
      absFinal "/data/wal" = some [1, 2, 3] := by
  let parentOf : Path → Path := fun _ => "/data"
  have hDur : modeDurableOn plat .full = true := modeDurableOn_full plat
  have hIov : (1 : Nat) ≤ 64 := by omega
  have hMax : (1 : Nat) ≤ 1024 := by omega
  have hVec1 : WritevAllTrace 64 1024 [[1], [2]] [1, 2] :=
    writevAllTrace_exists hIov hMax [[1], [2]]
  have hVec2 : WritevAllTrace 64 1024 [[3], [4]] [3, 4] :=
    writevAllTrace_exists hIov hMax [[3], [4]]
  let t0 : SyncTrace plat .full parentOf 64 1024 emptyFs emptyFs (fun _ => none) (fun _ => none) :=
    SyncTrace.refl emptyFs_clean (fun _ => rfl)
  let fs1 := atomicWriteState plat .full parentOf emptyFs "/data/stage" "/data/.tmp" 0 [1, 2] .done
  let abs1 := diskSet (fun _ => none) "/data/stage" [1, 2]
  have t1 : SyncTrace plat .full parentOf 64 1024 emptyFs fs1 (fun _ => none) abs1 :=
    SyncTrace.stepAtomicWritev t0 hDur rfl rfl (by decide) rfl hVec1
  let fs2 := syncDirFs plat .full parentOf "/data"
    (syncDirFs plat .full parentOf "/data" (renamePath fs1 "/data/stage" "/data/wal"))
  let abs2 := diskRename abs1 "/data/stage" "/data/wal"
  have hSNeW : "/data/stage" ≠ "/data/wal" := by decide
  have hFs1Stage : fs1.durDir "/data/stage" = some 0 := by
    simp only [fs1, atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               parentOf, hDur, Bool.true_and, decide_true, ↓reduceIte]
  have hFs1Ino : fs1.inodes 0 = some ⟨[1, 2], [1, 2], .clean, false⟩ := by
    simp only [fs1, atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               hDur, Bool.not_false, Bool.and_self, ↓reduceIte, Option.map_some]
  have t2 : SyncTrace plat .full parentOf 64 1024 emptyFs fs2 (fun _ => none) abs2 :=
    SyncTrace.stepAtomicRename t1 hDur hFs1Stage hFs1Ino hSNeW
  let fs3 := syncInode plat .full (appendInode fs2 0 [3, 4]) 0
  let abs3 := diskAppend abs2 "/data/wal" [3, 4]
  have hFs2Wal : fs2.durDir "/data/wal" = some 0 := by
    simp only [fs2, fs1, atomicWriteState, createFile, writeInode, syncInode, renamePath, syncDirFs,
               parentOf, hDur, Bool.true_and, decide_true, ↓reduceIte]
  have hFs2Ino : fs2.inodes 0 = some ⟨[1, 2], [1, 2], .clean, false⟩ := hFs1Ino
  have hFs2NoAlias : ∀ q, q ≠ "/data/wal" → fs2.durDir q ≠ some 0 := by
    intro q hqNe
    by_cases hqS : q = "/data/stage"
    · subst hqS
      simp only [fs2, fs1, atomicWriteState, createFile, writeInode, syncInode, renamePath,
                 syncDirFs, parentOf, hDur, hqNe, Bool.true_and, decide_true, ↓reduceIte,
                 ne_eq, reduceCtorEq, not_false_eq_true]
    · by_cases hqT : q = "/data/.tmp"
      · subst hqT
        simp only [fs2, fs1, atomicWriteState, createFile, writeInode, syncInode, renamePath,
                   syncDirFs, parentOf, hDur, hqNe, hqS, Bool.true_and, decide_true, ↓reduceIte,
                   ne_eq, reduceCtorEq, not_false_eq_true]
      · simp only [fs2, fs1, atomicWriteState, createFile, writeInode, syncInode, renamePath,
                   syncDirFs, parentOf, emptyFs, hDur, hqNe, hqS, hqT, Bool.true_and, decide_true,
                   ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  have t3 : SyncTrace plat .full parentOf 64 1024 emptyFs fs3 (fun _ => none) abs3 :=
    SyncTrace.stepWalAppendv t2 hDur hFs2Wal hFs2Ino hFs2NoAlias hVec2
  let fs4 := syncInode plat .full (truncateInode fs3 0 3) 0
  let abs4 := diskTruncate abs3 "/data/wal" 3
  have hFs3Wal : fs3.durDir "/data/wal" = some 0 := hFs2Wal
  have hFs3Ino : fs3.inodes 0 = some ⟨[1, 2, 3, 4], [1, 2, 3, 4], .clean, false⟩ := by
    simp only [fs3, syncInode, appendInode, hFs2Ino, hDur, Bool.not_false, Bool.and_self,
               ↓reduceIte, Option.map_some, List.cons_append, List.nil_append]
  have hFs3NoAlias : ∀ q, q ≠ "/data/wal" → fs3.durDir q ≠ some 0 := hFs2NoAlias
  have t4 : SyncTrace plat .full parentOf 64 1024 emptyFs fs4 (fun _ => none) abs4 :=
    SyncTrace.stepWalTruncate t3 hDur hFs3Wal hFs3Ino hFs3NoAlias
  refine ⟨fs4, abs4, t4, ?_⟩
  simp only [abs4, abs3, abs2, abs1, diskTruncate, diskAppend, diskRename, diskSet,
             ↓reduceIte, Option.map_some, List.cons_append, List.nil_append, List.take_succ_cons,
             List.take_zero]

end SyncFs.Spec
