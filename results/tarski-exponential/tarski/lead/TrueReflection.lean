import SlotInduction
import RadialForms
import SignedStep

/-!
Descent of every regular tuple over a compatible smaller DC model in a
model of the true exponential theory. This discharges both comparisons.
-/
namespace TarskiDC
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open Reg.Signed

theorem bounds_step : BoundsStep := by
  intro l hl ih
  apply @bounded_at Level.finite_bound l hl
  exact ih

theorem descent_step : DescentStep := by
  intro l hl ih hb
  apply @bounded_step l hl
  · exact ih
  · exact hb

theorem regular_range : Reg.RegularRange :=
  range_of_steps bounds_step descent_step

theorem true_back : TrueBack dcTheory ℝ :=
  Reg.regular_true_back regular_range

theorem macintyre_wilkie (sc : RealSchanuelConjecture) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  decidable_of_true_back sc true_back

end TarskiDC
#print axioms TarskiDC.true_back
#print axioms TarskiDC.macintyre_wilkie
