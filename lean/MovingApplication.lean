import MovingGeneric
import MovingFixed
import MovingCases
import MovingConversion

/-!
The family is split, with marks zero, -a, -b and infinity and point (n:1).
η, a and b are unrestricted subject to positivity and a < b.
-/
namespace Gap364.Moving
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem moving_of_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    MovingQuartic := by
  apply all_shifts_to_moving
  intro m hm
  exact close_cases (generic_frames forms m hm) (fixed_frames forms m hm)

theorem strong_via_moving {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c :=
  Quartic.conditional_strong (to_input (moving_of_forms forms))

end Gap364.Moving
#print axioms Gap364.Moving.moving_of_forms
#print axioms Gap364.Moving.strong_via_moving
