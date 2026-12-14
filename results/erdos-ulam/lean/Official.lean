import FormalConjectures.Wikipedia.ErdosUlamProblem
import Ulam

/-! The exact refutation requested by the frozen Left to Solve brief. -/

theorem OMA.disproof : ¬ (type_of% @ErdosUlamProblem.erdos_ulam_problem) :=
  Ulam.plane_nonexistence

#print OMA.disproof
#print axioms OMA.disproof
