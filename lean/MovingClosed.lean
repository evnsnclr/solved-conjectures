import MovingApplication
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
Here the proofs have no linear-forms hypothesis. The bounds apply to
integer shifts with n positive, 0 < a < b and η > 0.
-/
namespace Gap364.Moving
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem moving_quartic : MovingQuartic :=
  moving_of_forms uniformFormsBound

theorem quartic_input : Quartic.Input :=
  to_input moving_quartic

theorem strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c :=
  Quartic.conditional_strong quartic_input

end Gap364.Moving

#print Gap364.Moving.MovingQuartic
#print Gap364.Quartic.Input
#print axioms Gap364.Moving.moving_quartic
#print axioms Gap364.Moving.quartic_input
#print axioms Gap364.Moving.strong
