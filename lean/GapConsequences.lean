import GapCorrespondence

/-!
# Logical scope of the two-step power gap

The first consequence gives only a finite search range for a possible
headline witness. The second spells out the size requirement on a family
of counterexamples to the strong statement.
-/

namespace Gap364

theorem consecutive_cutoff (h : Strong) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, n.Powerful → (n+1).Powerful → (n+2).Powerful →
      (n : ℝ) < (2 : ℝ) ^ c⁻¹ := by
  obtain ⟨c, hc, hgap⟩ := all_shifts_of_logBound (logBound_iff_strong.mpr h)
  refine ⟨c, hc, ?_⟩
  intro n hn h1 h2
  apply (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg n) (by norm_num) hc).mpr
  simpa using hgap n 1 2 (by decide) (by decide) hn h1 h2

theorem consecutive_finite (h : Strong) :
    {n : ℕ | n.Powerful ∧ (n+1).Powerful ∧ (n+2).Powerful}.Finite := by
  obtain ⟨c, _, hcut⟩ := consecutive_cutoff h
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℝ) ^ c⁻¹)
  refine (Finset.range B).finite_toSet.subset ?_
  intro n hn
  have hlt := (hcut n hn.1 hn.2.1 hn.2.2).trans hB
  exact Finset.mem_range.mpr (by exact_mod_cast hlt)

/-- For every degree a counterexample must beat that entire degree,
    with a starting value larger than 2 to that degree. -/
theorem failure_iff :
    ¬ Strong ↔ ∀ m : ℕ, ∃ n a b : ℕ, Near n a b ∧ b^m < n ∧ 2^m < n := by
  constructor
  · intro h m
    by_contra bad
    apply h
    apply finish
    refine ⟨m, ?_⟩
    intro n a b hn
    have hle : n ≤ b^m := le_of_not_gt fun hbad =>
      bad ⟨n, a, b, hn, hbad, (Nat.pow_le_pow_left hn.hb m).trans_lt hbad⟩
    have hR : (n : ℝ) ≤ (b : ℝ)^m := by exact_mod_cast hle
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hn.hn) hR
    rwa [Real.log_pow] at hlog
  · intro h s
    obtain ⟨K, hK⟩ := logBound_iff_strong.mpr s
    obtain ⟨m, hm⟩ := exists_nat_gt K
    obtain ⟨n, a, b, hn, hlt, _⟩ := h m
    have hR : (b : ℝ)^m < (n : ℝ) := by exact_mod_cast hlt
    have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by have := hn.hb; omega)
    have hlog := Real.log_lt_log (pow_pos hb m) hR
    rw [Real.log_pow] at hlog
    exact (not_lt_of_ge ((hK n a b hn).trans
      (mul_le_mul_of_nonneg_right hm.le (Real.log_natCast_nonneg b)))) hlog

end Gap364

#print axioms Gap364.consecutive_finite
#print axioms Gap364.failure_iff
