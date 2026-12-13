import GapGeneric
import GapFixed

/-!
Both frame estimates, with their exceptional sets, applied under exactly
the uniform forms interface. The next module supplies the proven bound.
-/
namespace Gap364
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem apply_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    LogBound :=
  close_cases (generic_frames forms) (fixed_frames forms)

theorem strong_of_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c :=
  finish (apply_forms forms)

end Gap364

#print axioms Gap364.apply_forms
#print axioms Gap364.strong_of_forms
