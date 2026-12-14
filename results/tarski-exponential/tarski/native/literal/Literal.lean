import FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem
import TrueReflection
import RawBack
import NativeSchanuel

/-!
Direct application in the actual upstream environment. The two
`type_of%` expressions use the types of the original FC declarations.
Their proofs are excluded from both application terms.
-/

theorem TarskiExponentialFunctionProblem.realSchanuel :
    TarskiExponentialFunctionProblem.RealSchanuelConjecture :=
  TarskiCross.from_source TarskiCross.source

theorem OMA.conditional :
    type_of% @TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture :=
  TarskiDC.macintyre_wilkie

theorem OMA.solution :
    type_of% @TarskiExponentialFunctionProblem.tarski_exponential_function_problem :=
  TarskiDC.macintyre_wilkie TarskiExponentialFunctionProblem.realSchanuel

#print axioms TarskiExponentialFunctionProblem.realSchanuel
#print axioms OMA.conditional
#print axioms OMA.solution
#print OMA.solution

