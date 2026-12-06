import Lean

/-!
`fv_axioms`: `lake check`'s axiom gate, scoped to this project's own modules. Core Lean
only; run from the Lean project root after `lake build`:

    lake env lean --run <skill>/scripts/fv_axioms.lean [comparator.json]

Every declaration in a module under `Spec` or `Proofs` (generated extraction and models
included) may depend only on `permitted_axioms`. `Claims` is skipped: its theorems end in
`sorry` by design, and `lake comparator` judges them. Dependencies are not checked here:
Aeneas's library carries a native `bv_decide` axiom (`Aeneas.Std.U8.bv_mod_size` at
`d86aa34c`) that fails `lake check` for every Aeneas repo; `lake comparator` still rejects
it if any claim reaches it.
-/

open Lean

/-- The project's own module roots. -/
def roots : Array Name := #[`Spec, `Proofs]

unsafe def main (args : List String) : IO UInt32 := do
  let path := args.headD "comparator.json"
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let permitted := (← IO.ofExcept <| cfg.getObjValAs? (Array String) "permitted_axioms").map
    (·.toName)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true)
  let ours : Array (Name × Name) := env.constants.map₁.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if roots.contains mod.getRoot then acc.push (c, mod) else acc
    | none => acc
  -- `collectAxioms` reads each declaration's axioms as computed when its module compiled.
  let check : CoreM (Array String) := ours.filterMapM fun (c, mod) => do
    let extra := (← collectAxioms c).filter (!permitted.contains ·)
    return if extra.isEmpty then none else some s!"{c} ({mod}): {extra.toList}"
  let ctx : Core.Context := { fileName := "<fv_axioms>", fileMap := default, maxHeartbeats := 0 }
  let (bad, _) ← check.toIO ctx { env }
  let count := ours.size
  if bad.isEmpty then
    IO.println s!"fv_axioms: {count} declarations under {roots.toList} use only {permitted.toList}"
    return 0
  IO.eprintln s!"fv_axioms failed:\n{"\n".intercalate bad.toList}"
  return 1
