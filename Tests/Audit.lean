import SyncFs.Spec

/-!
Axiom audit for `SyncFs.Spec`.
Verify via `lake env lean Tests/Audit.lean` that every main theorem depends on
zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
-/

#print axioms SyncFs.Spec.cleanFs_crash_eq
#print axioms SyncFs.Spec.atomicWrite_step_crashSafe
#print axioms SyncFs.Spec.atomicWrite_durable
#print axioms SyncFs.Spec.atomicWrite_preserves_clean
#print axioms SyncFs.Spec.atomicWrite_preRename_rollback
#print axioms SyncFs.Spec.walAppend_crashSafe
#print axioms SyncFs.Spec.walAppend_durable
#print axioms SyncFs.Spec.walAppend_preserves_clean
#print axioms SyncFs.Spec.atomicRename_crashSafe
#print axioms SyncFs.Spec.atomicRename_durable
#print axioms SyncFs.Spec.omitting_syncAll_breaks_atomicWrite
#print axioms SyncFs.Spec.omitting_syncDir_breaks_atomicWrite_durability
#print axioms SyncFs.Spec.omitting_initial_syncDir_loses_new_wal
#print axioms SyncFs.Spec.advanceIovs_flatten
#print axioms SyncFs.Spec.advanceIovs_allNonEmpty
#print axioms SyncFs.Spec.advanceIovs_progress
#print axioms SyncFs.Spec.takeBatch_flatten
#print axioms SyncFs.Spec.takeBatch_valid
#print axioms SyncFs.Spec.writevBatchTrace_exact
#print axioms SyncFs.Spec.writevAllTrace_exact
