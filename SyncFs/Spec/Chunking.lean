module

public import SyncFs.Spec.Contract

public section

/-!
# `SyncFs.Spec.Chunking` — Formal Verification of Batched Vectored `writev` Splitting

Formalizes the chunking and partial-write advancement algorithms implemented in
`c/syncfs.c` (`syncfs_writev_all_fd` and `syncfs_writev_batch`):

- `advanceIovs`: exact model of advancing `(iovs[idx].iov_base, iovs[idx].iov_len)`
  after an arbitrary partial `writev(2)` return `w`.
- `takeBatch`: exact model of skipping empty chunks, capping each syscall at
  `maxIov` (`≤ IOV_MAX`) and `maxBytes` (`≤ 0x7ffff000`), and splitting oversized chunks.
- `advanceIovs_flatten`, `takeBatch_flatten`, `takeBatch_valid`, and
  `writevLoop_sound`: prove byte-for-byte preservation, POSIX syscall precondition
  safety, and strict progress across arbitrary partial splits and `EINTR` retries.
-/

namespace SyncFs.Spec

/--
Advance a list of `iovec` slices by `written` bytes, mirroring `syncfs_writev_batch`
in `c/syncfs.c`.
-/
@[expose] def advanceIovs : List Bytes → Nat → List Bytes
  | [], _ => []
  | c :: rest, w =>
    if w == 0 then
      c :: rest
    else if w < c.length then
      c.drop w :: rest
    else
      advanceIovs rest (w - c.length)

/-- Every chunk in `iovs` is non-empty. -/
@[expose] def AllNonEmpty (iovs : List Bytes) : Prop :=
  ∀ c ∈ iovs, c ≠ []

/--
A batch satisfies POSIX `writev(2)` preconditions for limits `(maxIov, maxBytes)`:
at least 1 and at most `maxIov` entries, every slice non-empty, and total bytes `≤ maxBytes`.
-/
@[expose] def ValidWritevBatch (maxIov maxBytes : Nat) (batch : List Bytes) : Prop :=
  1 ≤ batch.length ∧
  batch.length ≤ maxIov ∧
  AllNonEmpty batch ∧
  batch.flatten.length ≤ maxBytes

/--
**Theorem (`advanceIovs` Byte Preservation).**

Advancing `iovs` by `w` bytes splits `iovs.flatten` at exact byte offset `w`:
`iovs.flatten.take w ++ (advanceIovs iovs w).flatten = iovs.flatten`.
-/
theorem advanceIovs_flatten (iovs : List Bytes) (w : Nat) :
    iovs.flatten.take w ++ (advanceIovs iovs w).flatten = iovs.flatten := by
  induction iovs generalizing w with
  | nil =>
    simp [advanceIovs]
  | cons c rest ih =>
    unfold advanceIovs
    by_cases hw0 : w = 0
    · subst hw0
      simp
    · simp only [beq_iff_eq, hw0, ↓reduceIte]
      by_cases hlt : w < c.length
      · simp only [hlt, ↓reduceIte, List.flatten_cons]
        have hle : w ≤ c.length := Nat.le_of_lt hlt
        rw [List.take_append_of_le_length hle, ← List.append_assoc, List.take_append_drop]
      · simp only [hlt, ↓reduceIte, List.flatten_cons]
        have hge : c.length ≤ w := Nat.le_of_not_lt hlt
        rw [List.take_append, List.take_of_length_le hge, List.append_assoc, ih (w - c.length)]

/-- `advanceIovs` preserves the invariant that all remaining slices are non-empty. -/
theorem advanceIovs_allNonEmpty {iovs : List Bytes} (hNE : AllNonEmpty iovs) (w : Nat) :
    AllNonEmpty (advanceIovs iovs w) := by
  induction iovs generalizing w with
  | nil =>
    intro c hc
    simp [advanceIovs] at hc
  | cons c rest ih =>
    unfold advanceIovs
    have hRest : AllNonEmpty rest := fun x hx => hNE x (List.mem_cons_of_mem c hx)
    by_cases hw0 : w = 0
    · subst hw0
      simpa using hNE
    · simp only [beq_iff_eq, hw0, ↓reduceIte]
      by_cases hlt : w < c.length
      · simp only [hlt, ↓reduceIte]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxRest
        · intro hDrop
          have hLen := congrArg List.length hDrop
          simp at hLen
          omega
        · exact hRest x hxRest
      · simp only [hlt, ↓reduceIte]
        exact ih hRest (w - c.length)

/-- Strict byte-count decrease on any positive partial write `1 ≤ w` to a non-empty batch. -/
theorem advanceIovs_progress {iovs : List Bytes} {w : Nat}
    (hNonEmpty : iovs ≠ []) (hAll : AllNonEmpty iovs) (hw : 1 ≤ w) :
    (advanceIovs iovs w).flatten.length < iovs.flatten.length := by
  have hFlat := advanceIovs_flatten iovs w
  have hLenEq : (iovs.flatten.take w).length + (advanceIovs iovs w).flatten.length = iovs.flatten.length := by
    rw [← List.length_append, hFlat]
  have hPos : 0 < iovs.flatten.length := by
    cases iovs with
    | nil => exact absurd rfl hNonEmpty
    | cons c rest =>
      have hc : c ≠ [] := hAll c List.mem_cons_self
      have hcl : 0 < c.length := by
        cases c with
        | nil => exact absurd rfl hc
        | cons _ _ => simp
      rw [List.flatten_cons, List.length_append]
      omega
  have hTakePos : 0 < (iovs.flatten.take w).length := by
    rw [List.length_take]
    omega
  omega

/--
Construct one bounded `writev` batch from `chunks`, skipping empty chunks,
capping at `remIov` slices and `remBytes` total bytes, and splitting oversized chunks
(mirroring `syncfs_writev_all_fd` in `c/syncfs.c`).
-/
@[expose] def takeBatchAux (remIov remBytes : Nat) : List Bytes → List Bytes × List Bytes
  | [] => ([], [])
  | c :: rest =>
    if c.isEmpty then
      takeBatchAux remIov remBytes rest
    else if remIov == 0 || remBytes == 0 then
      ([], c :: rest)
    else if c.length ≤ remBytes then
      let (b, r) := takeBatchAux (remIov - 1) (remBytes - c.length) rest
      (c :: b, r)
    else
      ([c.take remBytes], c.drop remBytes :: rest)

/-- Extract the next `(batch, remainingChunks)` pair bounded by `(maxIov, maxBytes)`. -/
@[expose] def takeBatch (maxIov maxBytes : Nat) (chunks : List Bytes) : List Bytes × List Bytes :=
  takeBatchAux maxIov maxBytes chunks

/-- **Theorem (`takeBatch` Byte Preservation).** No byte is dropped, duplicated, or reordered. -/
theorem takeBatchAux_flatten (remIov remBytes : Nat) (chunks : List Bytes) :
    (takeBatchAux remIov remBytes chunks).1.flatten ++
      (takeBatchAux remIov remBytes chunks).2.flatten = chunks.flatten := by
  induction chunks generalizing remIov remBytes with
  | nil =>
    simp [takeBatchAux]
  | cons c rest ih =>
    unfold takeBatchAux
    by_cases hEmp : c.isEmpty
    · simp only [hEmp, ↓reduceIte]
      have hcNil : c = [] := List.isEmpty_iff.mp hEmp
      subst hcNil
      simpa using ih remIov remBytes
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
      by_cases hZero : remIov = 0 ∨ remBytes = 0
      · have hCond : (remIov == 0 || remBytes == 0) = true := by
          rcases hZero with h1 | h2
          · simp [h1]
          · simp [h2]
        simp [hCond]
      · have hCond : (remIov == 0 || remBytes == 0) = false := by
          simp [not_or.mp hZero]
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        by_cases hFit : c.length ≤ remBytes
        · simp only [hFit, ↓reduceIte, List.flatten_cons, List.append_assoc]
          rw [ih (remIov - 1) (remBytes - c.length)]
        · simp only [hFit, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
                     ← List.append_assoc, List.take_append_drop]

theorem takeBatch_flatten (maxIov maxBytes : Nat) (chunks : List Bytes) :
    (takeBatch maxIov maxBytes chunks).1.flatten ++
      (takeBatch maxIov maxBytes chunks).2.flatten = chunks.flatten :=
  takeBatchAux_flatten maxIov maxBytes chunks

private theorem takeBatchAux_bounds (remIov remBytes : Nat) (chunks : List Bytes) :
    (takeBatchAux remIov remBytes chunks).1.length ≤ remIov ∧
    AllNonEmpty (takeBatchAux remIov remBytes chunks).1 ∧
    (takeBatchAux remIov remBytes chunks).1.flatten.length ≤ remBytes := by
  induction chunks generalizing remIov remBytes with
  | nil =>
    refine ⟨Nat.zero_le _, ?_, Nat.zero_le _⟩
    intro _ h
    exact nomatch h
  | cons c rest ih =>
    unfold takeBatchAux
    by_cases hEmp : c.isEmpty
    · simp only [hEmp, ↓reduceIte]
      exact ih remIov remBytes
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
      have hcNE : c ≠ [] := fun h => hEmp (by simp [h])
      by_cases hZero : remIov = 0 ∨ remBytes = 0
      · have hCond : (remIov == 0 || remBytes == 0) = true := by
          rcases hZero with h1 | h2
          · simp [h1]
          · simp [h2]
        simp only [hCond, ↓reduceIte]
        refine ⟨Nat.zero_le _, ?_, Nat.zero_le _⟩
        intro _ h
        exact nomatch h
      · have hCond : (remIov == 0 || remBytes == 0) = false := by
          simp [not_or.mp hZero]
        have ⟨hIovPos, hBytesPos⟩ := not_or.mp hZero
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        by_cases hFit : c.length ≤ remBytes
        · simp only [hFit, ↓reduceIte]
          obtain ⟨hLen, hAll, hBytes⟩ := ih (remIov - 1) (remBytes - c.length)
          refine ⟨?_, ?_, ?_⟩
          · simp; omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxRest
            · exact hcNE
            · exact hAll x hxRest
          · rw [List.flatten_cons, List.length_append]
            omega
        · simp only [hFit, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · simp; omega
          · intro x hx
            simp at hx
            subst hx
            intro hTake
            have hL : (c.take remBytes).length = 0 := by rw [hTake]; rfl
            rw [List.length_take] at hL
            omega
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_take]
            omega

private theorem takeBatchAux_nonempty_of_nonempty {remIov remBytes : Nat} {chunks : List Bytes}
    (hIov : 1 ≤ remIov) (hBytes : 1 ≤ remBytes) (hData : chunks.flatten ≠ []) :
    (takeBatchAux remIov remBytes chunks).1 ≠ [] := by
  induction chunks with
  | nil =>
    simp at hData
  | cons c rest ih =>
    unfold takeBatchAux
    by_cases hEmp : c.isEmpty
    · simp only [hEmp, ↓reduceIte]
      have hcNil : c = [] := List.isEmpty_iff.mp hEmp
      subst hcNil
      simp only [List.flatten_cons, List.nil_append] at hData
      exact ih hData
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
      have hCond : (remIov == 0 || remBytes == 0) = false := by
        have h1 : remIov ≠ 0 := by omega
        have h2 : remBytes ≠ 0 := by omega
        simp [h1, h2]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      by_cases hFit : c.length ≤ remBytes
      · simp [hFit]
      · simp [hFit]

/--
**Theorem (`takeBatch` Precondition Safety).**

Whenever `1 ≤ maxIov`, `1 ≤ maxBytes`, and `chunks` contains at least one non-empty byte,
`takeBatch maxIov maxBytes chunks` returns a `ValidWritevBatch maxIov maxBytes` satisfying
all POSIX `writev(2)` bounds (`1 ≤ batch.length ≤ maxIov`, all slices non-empty,
`totalBytes ≤ maxBytes`).
-/
theorem takeBatch_valid {maxIov maxBytes : Nat} {chunks : List Bytes}
    (hIov : 1 ≤ maxIov) (hBytes : 1 ≤ maxBytes) (hData : chunks.flatten ≠ []) :
    ValidWritevBatch maxIov maxBytes (takeBatch maxIov maxBytes chunks).1 := by
  obtain ⟨hLen, hAll, hTot⟩ := takeBatchAux_bounds maxIov maxBytes chunks
  have hNE := takeBatchAux_nonempty_of_nonempty hIov hBytes hData
  have hPos : 1 ≤ (takeBatch maxIov maxBytes chunks).1.length := by
    cases hB : (takeBatch maxIov maxBytes chunks).1 with
    | nil => exact absurd hB hNE
    | cons _ _ => simp
  exact ⟨hPos, hLen, hAll, hTot⟩

/-- Adversarial outcome of a single `writev(2)` syscall in the formal model. -/
inductive WritevOutcome where
  /-- Syscall interrupted (`EINTR`): 0 bytes consumed, must retry. -/
  | eintr
  /-- Partial or full write of `n` bytes (`1 ≤ n ≤ batch.flatten.length`). -/
  | written (n : Nat)
  deriving Repr, BEq, DecidableEq

/--
Inductive trace relation `WritevBatchTrace maxIov maxBytes iovs emitted`:
every syscall step uses a `ValidWritevBatch`, handles arbitrary `EINTR`s and
partial splits `1 ≤ n ≤ iovs.flatten.length`, and emits `emitted` to the kernel.
-/
inductive WritevBatchTrace (maxIov maxBytes : Nat) : List Bytes → Bytes → Prop where
  | done : WritevBatchTrace maxIov maxBytes [] []
  | eintr {iovs emitted} :
      ValidWritevBatch maxIov maxBytes iovs →
      WritevBatchTrace maxIov maxBytes iovs emitted →
      WritevBatchTrace maxIov maxBytes iovs emitted
  | partialWrite {iovs emitted n} :
      ValidWritevBatch maxIov maxBytes iovs →
      1 ≤ n →
      n ≤ iovs.flatten.length →
      WritevBatchTrace maxIov maxBytes (advanceIovs iovs n) emitted →
      WritevBatchTrace maxIov maxBytes iovs (iovs.flatten.take n ++ emitted)

/--
**Theorem (Batch Trace Exactness).**

Any completed `WritevBatchTrace` over arbitrary `EINTR` retries and partial splits emits
the exact byte sequence `iovs.flatten`.
-/
theorem writevBatchTrace_exact {maxIov maxBytes : Nat} {iovs : List Bytes} {emitted : Bytes}
    (hTrace : WritevBatchTrace maxIov maxBytes iovs emitted) :
    emitted = iovs.flatten := by
  induction hTrace with
  | done => rfl
  | eintr _ _ ih => exact ih
  | partialWrite _ _ _ _ ih =>
    rw [ih, advanceIovs_flatten]

/--
Inductive trace relation for full `writevAll` across arbitrarily many batches.
-/
inductive WritevAllTrace (maxIov maxBytes : Nat) : List Bytes → Bytes → Prop where
  | empty {chunks} :
      chunks.flatten = [] →
      WritevAllTrace maxIov maxBytes chunks []
  | step {chunks bEmitted restEmitted} :
      chunks.flatten ≠ [] →
      WritevBatchTrace maxIov maxBytes (takeBatch maxIov maxBytes chunks).1 bEmitted →
      WritevAllTrace maxIov maxBytes (takeBatch maxIov maxBytes chunks).2 restEmitted →
      WritevAllTrace maxIov maxBytes chunks (bEmitted ++ restEmitted)

/--
**Theorem (End-to-End `writevAll` Byte-for-Byte Preservation).**

Across arbitrary chunk counts (including `> IOV_MAX`), interleaved empty chunks, oversized
chunks, `EINTR` retries, and arbitrary mid-`iovec` partial writes, the total bytes emitted
to the kernel equal `chunks.flatten` byte-for-byte.
-/
theorem writevAllTrace_exact {maxIov maxBytes : Nat} {chunks : List Bytes} {emitted : Bytes}
    (hTrace : WritevAllTrace maxIov maxBytes chunks emitted) :
    emitted = chunks.flatten := by
  induction hTrace with
  | empty hNil => exact hNil.symm
  | step _ hBatch _ ihRest =>
    rw [writevBatchTrace_exact hBatch, ihRest, takeBatch_flatten]

private theorem advanceIovs_length_le (iovs : List Bytes) (w : Nat) :
    (advanceIovs iovs w).length ≤ iovs.length := by
  induction iovs generalizing w with
  | nil => simp [advanceIovs]
  | cons c rest ih =>
    unfold advanceIovs
    by_cases hw0 : w = 0
    · subst hw0; simp
    · simp only [beq_iff_eq, hw0, ↓reduceIte]
      by_cases hlt : w < c.length
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have h := ih (w - c.length)
        simp; omega

private theorem advanceIovs_valid_or_nil {maxIov maxBytes : Nat} {iovs : List Bytes} {n : Nat}
    (hValid : ValidWritevBatch maxIov maxBytes iovs) (hn : 1 ≤ n) :
    advanceIovs iovs n = [] ∨ ValidWritevBatch maxIov maxBytes (advanceIovs iovs n) := by
  cases hNext : advanceIovs iovs n with
  | nil => exact Or.inl rfl
  | cons x xs =>
    apply Or.inr
    have hPos : 1 ≤ (x :: xs).length := by simp
    have hLenLe : (x :: xs).length ≤ maxIov := by
      have h1 := advanceIovs_length_le iovs n
      rw [hNext] at h1
      exact Nat.le_trans h1 hValid.2.1
    have hAll : AllNonEmpty (x :: xs) := by
      have h := advanceIovs_allNonEmpty hValid.2.2.1 n
      rw [hNext] at h
      exact h
    have hBytesLe : (x :: xs).flatten.length ≤ maxBytes := by
      have hNE : iovs ≠ [] := by
        intro hNil
        subst hNil
        have := hValid.1
        simp at this
      have hProg := advanceIovs_progress hNE hValid.2.2.1 hn
      rw [hNext] at hProg
      exact Nat.le_trans (Nat.le_of_lt hProg) hValid.2.2.2
    exact ⟨hPos, hLenLe, hAll, hBytesLe⟩

/--
**Theorem (Termination & Non-Vacuity of `WritevBatchTrace`).**

For *any* bounded non-stalling partial-write schedule `sched` (`1 ≤ sched b ≤ b.flatten.length`),
every valid batch admits a finite `WritevBatchTrace` emitting `iovs.flatten`.
-/
theorem writevBatchTrace_exists_for_schedule
    {maxIov maxBytes : Nat} (sched : List Bytes → Nat)
    (hSched : ∀ b, b ≠ [] → AllNonEmpty b → 1 ≤ sched b ∧ sched b ≤ b.flatten.length)
    (iovs : List Bytes)
    (hInit : iovs = [] ∨ ValidWritevBatch maxIov maxBytes iovs) :
    WritevBatchTrace maxIov maxBytes iovs iovs.flatten := by
  rcases hInit with rfl | hValid
  · exact WritevBatchTrace.done
  · have hNE : iovs ≠ [] := by
      intro hNil; subst hNil; have := hValid.1; simp at this
    have ⟨hGe1, hLe⟩ := hSched iovs hNE hValid.2.2.1
    have hTerm : (advanceIovs iovs (sched iovs)).flatten.length < iovs.flatten.length :=
      advanceIovs_progress hNE hValid.2.2.1 hGe1
    have hNextValid := advanceIovs_valid_or_nil hValid hGe1
    have hSub := writevBatchTrace_exists_for_schedule sched hSched (advanceIovs iovs (sched iovs)) hNextValid
    have hTrace := WritevBatchTrace.partialWrite hValid hGe1 hLe hSub
    rw [advanceIovs_flatten] at hTrace
    exact hTrace
termination_by iovs.flatten.length
decreasing_by exact hTerm

/--
**Theorem (Termination & Non-Vacuity of `WritevAllTrace`).**

For any `1 ≤ maxIov`, `1 ≤ maxBytes`, any input `chunks : List Bytes`, and any valid
partial-write schedule `sched`, there exists a completed `WritevAllTrace` emitting
`chunks.flatten`. This proves both termination and non-vacuity of the `writev` trace model.
-/
theorem writevAllTrace_exists_for_schedule
    {maxIov maxBytes : Nat} (hIov : 1 ≤ maxIov) (hBytes : 1 ≤ maxBytes)
    (sched : List Bytes → Nat)
    (hSched : ∀ b, b ≠ [] → AllNonEmpty b → 1 ≤ sched b ∧ sched b ≤ b.flatten.length)
    (chunks : List Bytes) :
    WritevAllTrace maxIov maxBytes chunks chunks.flatten := by
  by_cases hEmpty : chunks.flatten = []
  · rw [hEmpty]
    exact WritevAllTrace.empty hEmpty
  · have hValid := takeBatch_valid hIov hBytes hEmpty
    have hBatch := writevBatchTrace_exists_for_schedule sched hSched
      (takeBatch maxIov maxBytes chunks).1 (Or.inr hValid)
    have hBatchPos : 0 < (takeBatch maxIov maxBytes chunks).1.flatten.length := by
      cases hB : (takeBatch maxIov maxBytes chunks).1 with
      | nil =>
        have := hValid.1
        rw [hB] at this
        simp at this
      | cons c rest =>
        have hc : c ≠ [] := hValid.2.2.1 c (by rw [hB]; exact List.mem_cons_self)
        have hcl : 0 < c.length := by
          cases c with
          | nil => exact absurd rfl hc
          | cons _ _ => simp
        rw [List.flatten_cons, List.length_append]
        omega
    have hFlatEq := takeBatch_flatten maxIov maxBytes chunks
    have hLenEq :
        (takeBatch maxIov maxBytes chunks).1.flatten.length +
          (takeBatch maxIov maxBytes chunks).2.flatten.length =
        chunks.flatten.length := by
      rw [← List.length_append, hFlatEq]
    have hTerm : (takeBatch maxIov maxBytes chunks).2.flatten.length < chunks.flatten.length := by
      omega
    have hRest := writevAllTrace_exists_for_schedule hIov hBytes sched hSched
      (takeBatch maxIov maxBytes chunks).2
    have hStep := WritevAllTrace.step hEmpty hBatch hRest
    rw [hFlatEq] at hStep
    exact hStep
termination_by chunks.flatten.length
decreasing_by exact hTerm

/-- Concrete constructive non-vacuity witness (e.g., adversarial 1-byte-at-a-time partial writes). -/
theorem writevAllTrace_exists
    {maxIov maxBytes : Nat} (hIov : 1 ≤ maxIov) (hBytes : 1 ≤ maxBytes)
    (chunks : List Bytes) :
    WritevAllTrace maxIov maxBytes chunks chunks.flatten :=
  writevAllTrace_exists_for_schedule hIov hBytes (fun _ => 1) (by
    intro b hNE hAll
    refine ⟨Nat.le_refl 1, ?_⟩
    cases b with
    | nil => exact absurd rfl hNE
    | cons c rest =>
      have hc := hAll c List.mem_cons_self
      have hcl : 0 < c.length := by
        cases c with
        | nil => exact absurd rfl hc
        | cons _ _ => simp
      rw [List.flatten_cons, List.length_append]
      omega) chunks

end SyncFs.Spec
