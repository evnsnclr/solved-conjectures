import GapFinish

/-!
# A necessary upper bound for any strict all-index exponent in Erdős #364

The explicit triple and the logarithmic obstruction were reported publicly
by @0thomas on 2026-11-30 and repeated by @lastguru-net on 2026-12-01.
See https://lefttosolve.com/p/Erdos364.erdos_364.variants.strong/agent.txt .
The following local proof requires neither an enumeration nor knowledge of
the exact indices of the three terms. It has no implication for a fixed
exponent in a statement restricted to sufficiently large indices.
-/

namespace Gap364

private theorem represented_powerful (u v : ℕ) : Nat.Powerful (u^2 * v^3) := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow h) 2) _
  · have hsq := pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow h) 2
    exact dvd_mul_of_dvd_right (hsq.trans (pow_dvd_pow v (by decide : 2 ≤ 3))) _

/-- Three distinct powerful integers with span 242. -/
theorem witness_near : Near 105879134691 101 242 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [show (105879134691 : ℕ) = 8919^2 * 11^3 by norm_num]
    exact represented_powerful _ _
  · rw [show (105879134691 : ℕ) + 101 = 115043^2 * 2^3 by norm_num]
    exact represented_powerful _ _
  · rw [show (105879134691 : ℕ) + 242 = 143^2 * 173^3 by norm_num]
    exact represented_powerful _ _

/-- The next two powerful integers fit within any witnessed triple from n. -/
private theorem witnessed_span {n a b : ℕ} (h : Near n a b) {c : ℝ}
    (hg : ∀ k : ℕ, Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
      (Nat.nth Nat.Powerful k : ℝ) ^ c) :
    (n : ℝ) ^ c < (b : ℝ) := by
  classical
  let k := Nat.count Nat.Powerful n
  have hk : Nat.nth Nat.Powerful k = n := Nat.nth_count h.p0
  have hi : k < Nat.count Nat.Powerful (n+a) :=
    Nat.count_strict_mono h.p0 (by have := h.ha; omega)
  have hj : Nat.count Nat.Powerful (n+a) < Nat.count Nat.Powerful (n+b) :=
    Nat.count_strict_mono h.p1 (by have := h.hab; omega)
  have hidx : k+2 ≤ Nat.count Nat.Powerful (n+b) := by omega
  have ht := Nat.nth_monotone powerful_infinite hidx
  rw [Nat.nth_count h.p2] at ht
  have htle : (Nat.nth Nat.Powerful (k+2) : ℝ) ≤ (n : ℝ) + b := by exact_mod_cast ht
  have hle := Nat.nth_monotone powerful_infinite (Nat.le_add_right k 2)
  have hlt : (Nat.nth Nat.Powerful k : ℝ) ^ c <
      (Nat.nth Nat.Powerful (k+2) : ℝ) - (Nat.nth Nat.Powerful k : ℝ) := by
    simpa only [Nat.cast_sub hle] using hg k
  rw [hk] at hlt
  exact hlt.trans_le (sub_le_iff_le_add'.mpr htle)

/-- Exact necessary restriction for a strict coefficient-one estimate. -/
theorem witness_exponent {c : ℝ} (_hc : c > 0)
    (hg : ∀ k : ℕ, Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
      (Nat.nth Nat.Powerful k : ℝ) ^ c) :
    c < Real.log 242 / Real.log 105879134691 := by
  have ht := witnessed_span witness_near hg
  simp only [Nat.cast_ofNat] at ht
  have hn : (0 : ℝ) < 105879134691 := by norm_num
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hn c) ht
  rw [Real.log_rpow hn] at hlog
  exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 105879134691))).mpr hlog

/-- A simple rational comparison using integer powers and the strict logarithm. -/
theorem witness_log_lt : Real.log 242 / Real.log 105879134691 < (13 : ℝ) / 60 := by
  have hp : (242 : ℝ)^60 < (105879134691 : ℝ)^13 := by norm_num
  have hl := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  simp only [Nat.cast_ofNat] at hl
  rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]
  linarith only [hl]

theorem witness_exponent_rat {c : ℝ} (hc : c > 0)
    (hg : ∀ k : ℕ, Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
      (Nat.nth Nat.Powerful k : ℝ) ^ c) :
    c < (13 : ℝ) / 60 :=
  (witness_exponent hc hg).trans witness_log_lt

end Gap364

#print axioms Gap364.witness_near
#print axioms Gap364.witness_exponent
#print axioms Gap364.witness_log_lt
#print axioms Gap364.witness_exponent_rat
