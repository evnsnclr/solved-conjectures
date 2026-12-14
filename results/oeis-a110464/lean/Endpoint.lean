import Definition

/-!
# The excluded competitor

This diagnostic uses ε = 3. It is separate from the proof about adjacent
maximizers. At this exponent 3 wins on the exact domain, although 1 would
beat it if allowed.
-/

namespace OddCA

open OMA.S_oeis_a110464 CARatiosFC

private lemma scoreThree (k : ℕ) :
    gEps 3 k = (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (4 : ℕ) := by
  unfold gEps
  rw [show (1 : ℝ) + 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The first eligible integer is a maximizer at ε = 3. -/
theorem endpoint : OddlyCA 3 ∧ gEps 3 3 < gEps 3 1 := by
  have hs : ArithmeticFunction.sigma 1 3 = 4 := by
    simpa using sigma_prime_pow_succ Nat.prime_three 0
  have ht : gEps 3 3 = 4 / 81 := by
    rw [scoreThree, hs]
    norm_num
  refine ⟨⟨⟨1, rfl⟩, by decide, 3, by norm_num, ?_⟩, ?_⟩
  · intro k hk hk1
    change gEps 3 k ≤ gEps 3 3
    by_cases h : k = 3
    · exact h ▸ le_rfl
    obtain ⟨i, hi⟩ := hk
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have hk0 : 0 < (k : ℝ) := by linarith
    rw [scoreThree, ht]
    calc
      _ ≤ (k : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 k
      _ = 1 / (k : ℝ) ^ 2 := by field_simp
      _ ≤ 1 / (5 : ℝ) ^ 2 := by gcongr
      _ ≤ 4 / 81 := by norm_num
  · rw [ht, gEps_one]
    norm_num

end OddCA
