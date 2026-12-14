import TrueReflection
import RawBack
import NativeSchanuel

/-!
The positive answer to Tarski's exponential function problem at the
frozen FC revision. The imported arithmetic theorem is checked in the
same Lean kernel as the comparison and computability arguments.
-/
namespace TarskiExponentialFunctionProblem
open FirstOrder

theorem realSchanuel : RealSchanuelConjecture :=
  TarskiCross.from_source TarskiCross.source

theorem isDecidable_completeTheory_realExp_of_realSchanuelConjecture
    (h : RealSchanuelConjecture) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  TarskiDC.macintyre_wilkie h

theorem tarski_exponential_function_problem :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  TarskiDC.macintyre_wilkie realSchanuel

end TarskiExponentialFunctionProblem
#print axioms TarskiExponentialFunctionProblem.realSchanuel
#print axioms TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture
#print axioms TarskiExponentialFunctionProblem.tarski_exponential_function_problem
#print TarskiExponentialFunctionProblem.tarski_exponential_function_problem
