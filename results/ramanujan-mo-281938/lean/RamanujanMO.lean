import MO.H1
import MO.H2
import MO.H3

/-!
MathOverflow 281938, using the Left to Solve statement by @Dugongue and
reduction and structural proofs by @julianibarz. The predicate selects the
largest maximizer at each exponent. The index starts at zero.
-/

namespace OMA.S_mo_281938

/-- The ratio of two consecutive superior highly composite numbers is a prime. -/
theorem main : ∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Nat.nth IsSHC (j + 1) = p * Nat.nth IsSHC j := by
  exact OMA.R_mo_281938_R1.main OMA.mo281938H1 OMA.mo281938H2 OMA.mo281938H3

end OMA.S_mo_281938
