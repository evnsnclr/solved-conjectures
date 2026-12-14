import MO.R1
import AlaogluErdos

/-!
The collision isolated in MO 281938 and @julianibarz's R1.
AlaogluErdos proves the two-prime theorem, including its four-exponentials input.
-/

namespace OMA

/-- A threshold has a rational value. The cast respects division even at zero.
    R1 uses the lemma only at strictly positive indices. -/
theorem mo281938Threshold {p a : ℕ} {ε : ℝ}
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) :
    ∃ r : ℚ, (p : ℝ) ^ ε = r := by
  refine ⟨((a : ℚ) + 1) / (a : ℚ), ?_⟩
  push_cast
  exact h

/-- The missing irrational case. The rational case is already part of R1. -/
theorem mo281938H3 : R_mo_281938_R1.H3 := by
  intro p q a b hp hq hpq _ha _hb ε _hε hirr hpa hqb
  obtain ⟨k, hk⟩ :=
    ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
      p q ε hp hq hpq (mo281938Threshold hpa) (mo281938Threshold hqb)
  exact hirr.ne_int k hk

end OMA
