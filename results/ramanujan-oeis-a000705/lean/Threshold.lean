import OEIS.Reduction
import AlaogluErdos

/-!
The two-prime theorem used here is the primary Alaoglu–Erdős composition
(@LordMike, @ppleskov, OpenAI four exponentials, local integration).
R1.H2 has no irrationality premise. Both quotients are formed in ℚ
before casting to ℝ.
-/

namespace OMA

private lemma threshold_is_rational {p a : ℕ} {ε : ℝ}
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) :
    ∃ r : ℚ, (p : ℝ) ^ ε = r := by
  refine ⟨((a : ℚ) + 1) / (a : ℚ), ?_⟩
  simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using h

/-- At or above exponent one, the base at a prime threshold can only be two. -/
theorem threshold_base_two {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    {ε : ℝ} (hε : 1 ≤ ε)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) : p = 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.succ_le_of_lt ha)
  have hp2 : (p : ℝ) ≤ 2 := calc
    (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hp1 hε
    _ = ((a : ℝ) + 1) / (a : ℝ) := h
    _ ≤ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast ha : (0 : ℝ) < a)]
      linarith
  exact le_antisymm (by exact_mod_cast hp2) hp.two_le

/-- No two distinct primes tie at a common positive real exponent. -/
theorem oeisH2 : OMA.R_oeis_a000705_R1.H2 := by
  intro p q a b hp hq hpq ha hb ε hε hpa hqb
  obtain ⟨z, hz⟩ :=
    ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
      p q ε hp hq hpq (threshold_is_rational hpa) (threshold_is_rational hqb)
  have hzpos : 0 < z := by
    rw [hz] at hε
    exact_mod_cast hε
  have hε1 : 1 ≤ ε := by
    rw [hz]
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  exact hpq ((threshold_base_two hp ha hε1 hpa).trans (threshold_base_two hq hb hε1 hqb).symm)

end OMA
