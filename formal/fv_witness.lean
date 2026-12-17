import Lean

/-!
`fv_witness`: the vacuity gate `lake comparator` does not provide. Core Lean only; run from
the Lean project root after `lake build`:

    lake env lean --run <skill>/scripts/fv_witness.lean [comparator.json]

For every claim in `theorem_names` (except `*.witness` entries) whose statement in the
challenge module has a hypothesis, it requires `<claim>.witness` to be listed in
`theorem_names` too, with exactly the type `∃ data, hyp₁ ∧ … ∧ hypₙ` derived from the
claim (universe parameters set to zero). Comparator then checks that the witness is proven,
like any claim. A claim whose hypotheses cannot be witnessed this way is listed in
`nowitness` in `comparator.json` (an extra key comparator ignores), with a reason.
-/

open Lean Meta

/-- `∃ data, hyp₁ ∧ … ∧ hypₙ` for `∀ data/hyps, concl`, or `none` without hypotheses. -/
def witnessGoal (ty : Expr) : MetaM (Option Expr) :=
  forallTelescope ty fun xs _ => do
    let mut data := #[]
    let mut hyps := #[]
    for x in xs do
      if ← isProp (← inferType x) then hyps := hyps.push x else data := data.push x
    if hyps.isEmpty then return none
    let mut body ← inferType hyps.back!
    for h in hyps.pop.reverse do body ← mkAppM ``And #[← inferType h, body]
    if body.hasAnyFVar (hyps.contains <| .fvar ·) then
      throwError "a hypothesis depends on another hypothesis' proof"
    for x in data.reverse do body ← mkAppM ``Exists #[← mkLambdaFVars #[x] body]
    return some body

def check (claims : Array Name) (exempt : Array Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut errs := #[]
  for c in claims do
    if c.isStr && c.getString! == "witness" || exempt.contains c then continue
    let some ci := env.find? c | errs := errs.push s!"{c}: not in the challenge module"; continue
    let ty := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
    try
      let some goal ← witnessGoal ty | continue
      let w := c.str "witness"
      if !claims.contains w then
        errs := errs.push s!"{c}: has hypotheses; add {w} to the challenge and theorem_names"
      else match env.find? w with
        | none => errs := errs.push s!"{w}: listed but not in the challenge module"
        | some wi =>
          unless ← isDefEq wi.type goal do
            errs := errs.push s!"{w}: states {← ppExpr wi.type}, expected {← ppExpr goal}"
    catch e =>
      errs := errs.push s!"{c}: {← e.toMessageData.toString}; list it in nowitness with a reason"
  return errs

def names (j : Json) (key : String) : Except String (Array Name) :=
  match j.getObjVal? key with
  | .error _ => pure #[]
  | .ok (.arr a) => a.mapM fun v => (·.toName) <$> v.getStr?
  | .ok (.obj o) => pure <| o.toArray.map (·.1.toName)
  | .ok _ => throw s!"{key}: expected an array or object"

unsafe def main (args : List String) : IO UInt32 := do
  let path := args.headD "comparator.json"
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let mod ← IO.ofExcept <| (·.toName) <$> (cfg.getObjValAs? String "challenge_module")
  let claims ← IO.ofExcept <| names cfg "theorem_names"
  let exempt ← IO.ofExcept <| names cfg "nowitness"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := mod }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<fv_witness>", fileMap := default, maxHeartbeats := 0 }
  let (errs, _) ← ((check claims exempt).run' {} {}).toIO ctx { env }
  if errs.isEmpty then
    IO.println s!"fv_witness: every hypothesised claim in {path} has a matching witness"
    return 0
  IO.eprintln s!"fv_witness failed:\n{"\n".intercalate errs.toList}"
  return 1
