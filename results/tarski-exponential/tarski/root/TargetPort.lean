import TargetSyntax
import TrueReflection

/-! Check syntactic equality of the elaborated conclusion before export. -/
open TarskiExponentialFunctionProblem

run_elab do
  let .forallE _ _ x _ := (← Lean.getConstInfo ``targetSyntax).type
    | throwError "Unexpected identity shape"
  let .forallE _ h y _ := (← Lean.getConstInfo ``TarskiDC.macintyre_wilkie).type
    | throwError "Unexpected conditional theorem shape"
  unless h == Lean.mkConst ``RealSchanuelConjecture do
    throwError "Unexpected hypothesis"
  unless x == y do throwError "Decision theorem conclusion differs from frozen target"
  IO.println (reprStr y)
