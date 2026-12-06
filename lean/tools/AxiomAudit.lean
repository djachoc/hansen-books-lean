import Hansen_PSE
import Hansen_METRICS
import Lean

/-!
Axiom audit for the two libraries. Run it from the `lean/` folder, after `lake build`:

    lake env lean tools/AxiomAudit.lean

All declarations defined in the library modules are checked. The public count includes
non-internal declarations in the library namespace.
-/

open Lean Elab Command

/-- Check every declaration defined in modules under `ns` and report the public count. -/
def hansenAxiomAudit (ns : Name) : CommandElabM Unit := do
  let env <- getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.allImportedModuleNames
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx => if ns.isPrefixOf modules[idx.toNat]! then acc.push n else acc
    | none => acc
  let publicCount := (names.filter fun n => ns.isPrefixOf n && !n.isInternal).size
  if names.isEmpty then
    throwError "axiom audit: no declarations found in namespace {ns}"
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    let axs <- collectAxioms n
    let extra := axs.filter (fun a => !standard.contains a)
    unless extra.isEmpty do
      bad := bad.push (n, extra)
  for (n, axs) in bad do
    logError m!"{n} depends on non-standard axioms {axs}"
  if bad.isEmpty then
    logInfo m!"AXIOM AUDIT PASSED: {publicCount} {ns} public declarations ({names.size} checked) use only propext, Classical.choice and Quot.sound"

elab "#hansen_axiom_audit" : command => do
  hansenAxiomAudit `Hansen_PSE
  hansenAxiomAudit `Hansen_METRICS

#hansen_axiom_audit
