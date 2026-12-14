import Lean
import SyncFs
import SyncFs.Spec

/-!
Programmatic CI Audit for `lean-syncfs` (NOT imported by runtime binaries).

Enforces two invariants across the entire package:
1. **Pure-Axiom Audit (`SyncFs.Spec.*`):**
   Automatically discovers **every** declaration in the `SyncFs.Spec` namespace
   (no manual theorem list that can drift) and verifies its transitive axiom set
   is a subset of `{propext, Quot.sound}` — forbidding `sorryAx`, `Classical.choice`,
   `Lean.ofReduceBool`, `Lean.trustCompiler`, and any custom `axiom`.
2. **Runtime TCB Allowlist Audit (`SyncFs.*` excluding `SyncFs.Spec.*`):**
   Automatically inspects **every** declaration under `SyncFs` and verifies:
   - Zero `@[implemented_by]` overrides,
   - Zero custom `axiom`s,
   - Zero `unsafe` declarations,
   - Every `@[extern]` and `opaque` declaration matches the exact checked-in TCB allowlist
     (19 POSIX C FFI functions + 1 opaque handle type `SyncFs.SyncFile`), with zero missing
     and zero unapproved entries.
-/

open Lean

private def allowedSpecAxioms : NameSet :=
  NameSet.empty
    |>.insert ``propext
    |>.insert ``Quot.sound

private def expectedExterns : NameSet :=
  NameSet.empty
    |>.insert `SyncFs.SyncFile.openAppend
    |>.insert `SyncFs.SyncFile.openReadWriteAppend
    |>.insert `SyncFs.SyncFile.openCreateTrunc
    |>.insert `SyncFs.SyncFile.openReadWrite
    |>.insert `SyncFs.SyncFile.openReadOnly
    |>.insert `SyncFs.SyncFile.writeAll
    |>.insert `SyncFs.SyncFile.writevAll
    |>.insert `SyncFs.SyncFile.syncData
    |>.insert `SyncFs.SyncFile.syncAll
    |>.insert `SyncFs.SyncFile.writeAllAndSync
    |>.insert `SyncFs.SyncFile.writevAllAndSync
    |>.insert `SyncFs.SyncFile.pread
    |>.insert `SyncFs.SyncFile.pwriteAll
    |>.insert `SyncFs.SyncFile.size
    |>.insert `SyncFs.SyncFile.truncate
    |>.insert `SyncFs.SyncFile.close
    |>.insert `SyncFs.SyncFile.lock
    |>.insert `SyncFs.SyncFile.tryLock
    |>.insert `SyncFs.SyncFile.unlock
    |>.insert `SyncFs.syncFile
    |>.insert `SyncFs.syncDir
    |>.insert `SyncFs.atomicRename
    |>.insert `SyncFs.atomicWriteFile
    |>.insert `SyncFs.atomicWriteFilev

private def expectedOpaques : NameSet :=
  expectedExterns.insert `SyncFs.SyncFile

private def isPrefixOf (pfx n : Name) : Bool :=
  pfx.isPrefixOf n

/-- Lean's inductive elaborator emits `T.ctorIdx` with `@[implemented_by T.ctorIdx._impl]`
    (where `T.ctorIdx._impl` is compiler-generated `unsafe` tag extraction). -/
private def isCompilerCtorIdx : Name → Bool
  | .str _ "ctorIdx" => true
  | .str (.str _ "ctorIdx") "_impl" => true
  | _ => false

#eval show MetaM Unit from do
  let env ← getEnv
  let mut specCount : Nat := 0
  let mut runtimeCount : Nat := 0
  let mut foundExterns : NameSet := {}
  let mut foundOpaques : NameSet := {}
  let mut violations : Array String := #[]

  for (name, info) in env.constants.map₁.toList do
    if isPrefixOf `SyncFs.Spec name then
      specCount := specCount + 1
      let axioms ← collectAxioms name
      for ax in axioms do
        if !allowedSpecAxioms.contains ax then
          violations := violations.push s!"[Spec axiom] {name} depends on disallowed axiom {ax}"
      if isExtern env name then
        violations := violations.push s!"[Spec extern] unexpected @[extern] in SyncFs.Spec: {name}"
      if !isCompilerCtorIdx name then
        if let some impl := Compiler.getImplementedBy? env name then
          violations := violations.push s!"[Spec impl_by] unexpected @[implemented_by] in SyncFs.Spec: {name} -> {impl}"
      match info with
      | .axiomInfo _ =>
        violations := violations.push s!"[Spec axiom decl] custom axiom in SyncFs.Spec: {name}"
      | _ =>
        if info.isUnsafe && !isCompilerCtorIdx name then
          violations := violations.push s!"[Spec unsafe] unsafe decl in SyncFs.Spec: {name}"
    else if isPrefixOf `SyncFs name then
      runtimeCount := runtimeCount + 1
      if !isCompilerCtorIdx name then
        if let some impl := Compiler.getImplementedBy? env name then
          violations := violations.push s!"[Runtime impl_by] unapproved @[implemented_by]: {name} -> {impl}"
      if isExtern env name then
        foundExterns := foundExterns.insert name
        if !expectedExterns.contains name then
          violations := violations.push s!"[Runtime extern] unapproved @[extern]: {name}"
      match info with
      | .axiomInfo _ =>
        violations := violations.push s!"[Runtime axiom] custom axiom in SyncFs: {name}"
      | .opaqueInfo _ =>
        foundOpaques := foundOpaques.insert name
        if !expectedOpaques.contains name then
          violations := violations.push s!"[Runtime opaque] unapproved opaque: {name}"
      | _ =>
        if info.isUnsafe && !isCompilerCtorIdx name then
          violations := violations.push s!"[Runtime unsafe] unsafe decl in SyncFs: {name}"

  for expected in expectedExterns do
    if !foundExterns.contains expected then
      violations := violations.push s!"[Stale allowlist] expected @[extern] not found: {expected}"
  for expected in expectedOpaques do
    if !foundOpaques.contains expected then
      violations := violations.push s!"[Stale allowlist] expected opaque not found: {expected}"

  if specCount == 0 then
    violations := violations.push "Audit found 0 SyncFs.Spec declarations!"
  if runtimeCount == 0 then
    violations := violations.push "Audit found 0 SyncFs runtime declarations!"

  if !violations.isEmpty then
    throwError "Audit FAILED ({violations.size} violations):\n{"\n".intercalate violations.toList}"

  IO.println s!"[AUDIT PASS] SyncFs.Spec: {specCount} declarations checked (axioms ⊆ \{propext, Quot.sound}; 0 sorry, 0 Classical.choice, 0 ofReduceBool, 0 trustCompiler)."
  IO.println s!"[AUDIT PASS] SyncFs runtime TCB: {runtimeCount} declarations checked (exact {foundExterns.size} @[extern], {foundOpaques.size} opaque, 0 @[implemented_by], 0 axiom, 0 unsafe)."
