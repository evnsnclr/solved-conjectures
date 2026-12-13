import GapDegreeApplication
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
A specified exponent with an unspecified threshold. The primary theorem
GapStrong has one unspecified positive exponent valid at every index.
-/
namespace Gap364.Degree
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

def D : ℕ := JetCount.exceptionalDegree 3 2 18000

theorem affine : Affine D := affine_of_forms uniformFormsBound

theorem eventual : EventuallyAt D := affine_eventual affine

end Gap364.Degree
#print Gap364.Degree.D
#print Gap364.Degree.slope
#print Gap364.Degree.power
#print Gap364.Degree.EventuallyAt
#print axioms Gap364.Degree.affine
#print axioms Gap364.Degree.eventual
