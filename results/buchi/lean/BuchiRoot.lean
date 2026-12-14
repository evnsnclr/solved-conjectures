import BuchiEquation
import BuchiEscape
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
# Büchi's problem over the integers

The arithmetic theorem of OpenAI is used over ℚ only. The intermediate
finite set is for a length obtained from a polynomial degree.
-/
namespace Buchi

/-- Finiteness at some length via non-density at 27 and translations. -/
theorem finite_long_blocks : ∃ N : ℕ, 27 ≤ N ∧ (badPairs N).Finite := by
  obtain ⟨d, P, hP, hd, h⟩ :=
    Forms.equation OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound
  exact ⟨d * 2 + 27, Nat.le_add_left _ _, finite_badPairs_of_polynomial_escape hP hd h⟩

/-- The existential target from FormalConjectures.Wikipedia.Buchi, lines 42–43. -/
theorem buchi_problem :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M := by
  obtain ⟨N, hN, h⟩ := finite_long_blocks
  exact of_finite_badPairs (by omega) h

end Buchi

#print axioms Buchi.of_finite_B27
#print axioms Buchi.finite_long_blocks
#print axioms Buchi.buchi_problem
