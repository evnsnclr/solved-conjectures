import GapBase
import Mathlib.Order.Preorder.Finite

/-!
# Erdős #364, conversion of the logarithmic estimate

The estimate is needed only for shifts b ≤ n. This file handles every
other case (including n = 0) and specializes to the exact Nat.nth
enumeration from the Formal Conjectures statement.
-/

namespace Gap364

private theorem squares_powerful (m : ℕ) : Nat.Powerful (m ^ 2) := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdvd) 2

theorem powerful_infinite : (Set.ofPred Nat.Powerful).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  exact ⟨(n + 1) ^ 2, squares_powerful _, by nlinarith⟩

/-- A single real exponent for all triples, including nonconsecutive indices. -/
theorem all_shifts_of_logBound (h : LogBound) :
    ∃ (c : ℝ) (_h : c > 0), ∀ n a b : ℕ, 0 < a → a < b →
      n.Powerful → (n+a).Powerful → (n+b).Powerful →
      (n : ℝ) ^ c < (b : ℝ) := by
  obtain ⟨K, hK⟩ := h
  have hM : 0 < max K 1 + 1 := by linarith [le_max_right K 1]
  have hc : 0 < (max K 1 + 1)⁻¹ := inv_pos.mpr hM
  refine ⟨(max K 1 + 1)⁻¹, hc, ?_⟩
  intro n a b ha hab hn hy hz
  have hb : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · rw [h0, Nat.cast_zero, Real.zero_rpow hc.ne']
    exact hb0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hblog := Real.log_pos hb
  have hlog : Real.log n ≤ max K 1 * Real.log b := by
    by_cases hbn : b ≤ n
    · exact (hK n a b ⟨ha, hab, hbn, hn, hy, hz⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 1) hblog.le)
    · have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (lt_of_not_ge hbn).le
      calc
        Real.log n ≤ Real.log b := Real.log_le_log hn0 hnb
        _ = 1 * Real.log b := (one_mul _).symm
        _ ≤ max K 1 * Real.log b :=
          mul_le_mul_of_nonneg_right (le_max_right K 1) hblog.le
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hn0 _) hb0, Real.log_rpow hn0,
    inv_mul_lt_iff₀ hM, add_mul, one_mul]
  exact hlog.trans_lt (lt_add_of_pos_right _ hblog)

/-- Exact shape of Erdős #364, strong variant, including index zero. -/
theorem finish (h : LogBound) :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c := by
  obtain ⟨c, hc, hgap⟩ := all_shifts_of_logBound h
  refine ⟨c, hc, ?_⟩
  intro k
  let n := Nat.nth Nat.Powerful k
  let y := Nat.nth Nat.Powerful (k + 1)
  let z := Nat.nth Nat.Powerful (k + 2)
  have hny : n < y := Nat.nth_strictMono powerful_infinite (Nat.lt_succ_self k)
  have hyz : y < z := Nat.nth_strictMono powerful_infinite (Nat.lt_succ_self (k+1))
  have hnz : n ≤ z := (hny.trans hyz).le
  have hy : (n + (y - n)).Powerful := by
    rw [Nat.add_sub_of_le hny.le]
    exact Nat.nth_mem_of_infinite powerful_infinite (k+1)
  have hz : (n + (z - n)).Powerful := by
    rw [Nat.add_sub_of_le hnz]
    exact Nat.nth_mem_of_infinite powerful_infinite (k+2)
  have span := hgap n (y-n) (z-n) (by omega) (by omega)
    (Nat.nth_mem_of_infinite powerful_infinite k) hy hz
  simpa only [Nat.cast_sub hnz] using span

end Gap364
