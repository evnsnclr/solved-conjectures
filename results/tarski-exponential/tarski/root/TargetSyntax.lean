import Frozen
import Lean

/-!
Expose the elaborated frozen proposition, including type class arguments.
This diagnostic proves only an identity. The independent checker checks
the actual application of the decision theorem to real Schanuel.
-/
namespace TarskiExponentialFunctionProblem
open FirstOrder
theorem targetSyntax
    (h : (Language.orderedExpField.completeTheory ℝ).IsDecidable) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  h

run_elab do
  let .forallE _ x y _ := (← Lean.getConstInfo ``targetSyntax).type
    | throwError "Unexpected identity shape"
  unless x == y do throwError "Mismatched identity type"
  IO.println (reprStr x)

end TarskiExponentialFunctionProblem
