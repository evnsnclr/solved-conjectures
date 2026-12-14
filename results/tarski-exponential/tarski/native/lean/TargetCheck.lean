import TargetSyntax
import Full

/-! Syntactic checks after elaboration. These diagnostics are outside
the transitive proof dependencies of the decision theorem. -/
open FirstOrder Lean TarskiExponentialFunctionProblem

run_elab do
  let .forallE _ expected expected' _ := (← getConstInfo ``targetSyntax).type
    | throwError "Expected the frozen identity"
  let .thmInfo root ← getConstInfo ``tarski_exponential_function_problem
    | throwError "The root must be a theorem"
  unless expected == expected' && expected == root.type && root.levelParams.isEmpty do
    throwError "The target differs from the elaborated frozen type"
  let .forallE _ sc cod _ := (← getConstInfo ``TarskiDC.macintyre_wilkie).type
    | throwError "Expected one premise"
  unless sc == mkConst ``RealSchanuelConjecture && cod == root.type do
    throwError "Unexpected Macintyre–Wilkie type"
  let checkApp (t f a : Name) : CoreM Unit := do
    let .thmInfo v ← getConstInfo t | throwError "Expected a theorem at {t}"
    unless v.value.consumeMData == mkApp (mkConst f) (mkConst a) do
      throwError "Unexpected application at {t}"
    IO.println s!"{t} = {f} {a}"
  checkApp ``tarski_exponential_function_problem ``TarskiDC.macintyre_wilkie ``realSchanuel
  checkApp ``realSchanuel ``TarskiCross.from_source ``TarskiCross.source
  checkApp ``TarskiCross.source `MIT34.TarskiCross.represented
    `MIT34.TarskiExponentialFunctionProblem.realSchanuel
  checkApp `MIT34.TarskiExponentialFunctionProblem.realSchanuel
    `MIT34.TarskiExponentialFunctionProblem.realSchanuelConjecture_of_schanuelConjecture
    `OAI.NumberTheory.Transcendence.schanuel
  IO.println "unconditional target verified with all arguments"
