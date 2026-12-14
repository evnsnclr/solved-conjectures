import Literal

/-! Compare the actual upstream declarations and solutions.
This diagnostic is outside the transitive closure of either solution. -/
open Lean TarskiExponentialFunctionProblem

run_elab do
  let .thmInfo root ← getConstInfo ``OMA.solution | throwError "missing solution"
  let .thmInfo orig ← getConstInfo ``tarski_exponential_function_problem | throwError "missing target"
  let .thmInfo cond ← getConstInfo ``OMA.conditional | throwError "missing conditional"
  let .thmInfo mw ← getConstInfo ``isDecidable_completeTheory_realExp_of_realSchanuelConjecture
    | throwError "missing original conditional"
  unless root.type.equal orig.type && root.levelParams.isEmpty &&
      cond.type.equal mw.type && cond.levelParams.isEmpty do
    throwError "literal type mismatch"
  unless root.value.consumeMData ==
      mkApp (mkConst ``TarskiDC.macintyre_wilkie) (mkConst ``realSchanuel) do
    throwError "wrong application"
  let expected := [`propext, `Classical.choice, `Quot.sound]
  for name in [``OMA.solution, ``OMA.conditional, ``realSchanuel] do
    let ax ← collectAxioms name
    unless ax.size == 3 && expected.all ax.contains do throwError "unexpected axioms for {name}"
  IO.println (reprStr orig.type)
  IO.println "literal upstream type and solution checked"

