import Lean4Lean.Replay

/-!
A small driver for the published Lean4Lean kernel port. It starts with
an empty extension-free environment. The requested theorem must be present
at the end with the identical stored type and proof. A second name can be
supplied as an obligatory dependency. The axiom inventory must match.
-/
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let inventory :: mod :: decl :: required := args
    | throw <| IO.userError "need inventory module theorem [required theorem dependency ...]"
  let mn := mod.toName
  let dn := decl.toName
  Lean.withImportModules #[{module := mn}] {} (trustLevel := 0) fun env => do
    let some (.thmInfo old) := env.find? dn
      | throw <| IO.userError s!"missing theorem {dn}"
    let ctx : Lean4Lean.Replay.Context :=
      { newConstants := env.constants.map₁, checkQuot := true }
    IO.println s!"Lean4Lean empty environment, target {dn} from {mn}"
    (← IO.getStdout).flush
    let (count, re) ← Lean4Lean.Replay.replay ctx (.empty mn (stage₁ := false)) (some dn)
    let some (.thmInfo th) := re.find? dn
      | throw <| IO.userError s!"theorem {dn} missing from replay"
    unless old.type == th.type && old.value == th.value && old.levelParams == th.levelParams do
      throw <| IO.userError "theorem changed"
    for name in required do
      let some (.thmInfo _) := re.find? name.toName
        | throw <| IO.userError s!"missing dependency {name}"
      IO.println s!"required theorem found {name}"
    let mut axioms : List Name := []
    let mut total := 0
    let output ← IO.FS.Handle.mk inventory .write
    for (n, c) in re.constants do
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
      if let .axiomInfo _ := c then axioms := n :: axioms
      total := total + 1
      let some src := env.find? n | throw <| IO.userError s!"missing source {n}"
      unless src.type == c.type && src.levelParams == c.levelParams &&
          src.value? true == c.value? true do
        throw <| IO.userError s!"replayed type or value changed {n}"
      output.putStrLn (toString n)
    output.flush
    IO.println s!"inventory {total} entries with matching types and values"
    IO.println s!"axioms {axioms}"
    unless axioms.length == 3 && (["propext", "Classical.choice", "Quot.sound"].map String.toName).all axioms.contains do
      throw <| IO.userError "unexpected axiom inventory"
    IO.println s!"PASS {count} kernel additions by Lean4Lean with identical target type and body"
    return 0
