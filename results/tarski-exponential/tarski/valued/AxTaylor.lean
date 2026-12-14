import AxControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorial.Basic

namespace TarskiAx
noncomputable section

variable {ι C K Γ : Type} [Fintype ι] [Field C] [Field K] [CharZero K]
  [Algebra C K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

def tay (x : K) (n : ℕ) := ∑ k ∈ Finset.range (n+1), x ^ k / (k.factorial : K)

lemma tay_deriv (d : Derivation C K K) (x : K) (n : ℕ) :
    d (tay x (n+1)) = tay x n * d x := by
  unfold tay
  rw [map_sum, Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, d.map_one_eq_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d.leibniz_div_const _ _ (d.map_natCast _), d.leibniz_pow,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
  have h : (↑(k + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [Nat.add_sub_cancel]
  field_simp

omit [CharZero K] in
lemma Scale.shrink (H : Scale C v) {γ δ : Γ} (hγ : γ < 1) (hδ : 0 < δ) (b : Γ) :
    ∃ n : ℕ, b * γ^n < δ := by
  rcases eq_or_ne b 0 with rfl|hb
  · exact ⟨0, by simpa⟩
  obtain ⟨n,hn⟩ := H.small γ (δ/b) hγ (div_pos hδ (pos_of_ne_zero hb))
  exact ⟨n, by rw [mul_comm]; exact (lt_div_iff₀ (pos_of_ne_zero hb)).mp hn⟩

/-- It suffices to request control of one input and one Taylor remainder. -/
lemma tay_bound {χ : Weight v} {d : Derivation C K K}
    {x y : K} (hy : v y = 1)
    (ht : ∀ n, v (y - tay x n) ≤ v x ^ (n+1))
    (n : ℕ) (ha : Good χ d x) (hb : Good χ d (y - tay x (n+1))) :
    v (y⁻¹ * d y - d x) ≤ v x ^ (n+2) := by
  have hne := vne v (hy.trans_ne one_ne_zero)
  have he : y⁻¹ * d y - d x = y⁻¹ * (d (y - tay x (n+1)) - (y - tay x n) * d x) := by
    rw [map_sub,tay_deriv]
    field_simp
    ring
  rw [he, map_mul, v.map_inv, hy, inv_one, one_mul]
  apply v.map_sub_le (hb.bound.trans (ht (n+1)))
  rw [map_mul, pow_succ]
  exact mul_le_mul (ht n) ha.bound zero_le zero_le

theorem small_disc (H : Scale C v) {χ : Weight v} (h : Approx C χ)
    (x y : ι → K) (hx : ∀ i, v (x i) < 1) (hy : ∀ i, v (y i) = 1)
    (ht : ∀ i n, v (y i - tay (x i) n) ≤ v (x i) ^ (n+1))
    (c : ι → K) {δ : Γ} (hδ : 0 < δ) (S : Finset K) :
    ∃ d : Derivation C K K, (∀ z ∈ S, Good χ d z) ∧
      v (∑ i, c i * ((y i)⁻¹ * d (y i) - d (x i))) < δ := by
  classical
  choose n hn using fun i => H.shrink (hx i) hδ (v (c i))
  let f i := y i - tay (x i) (n i+1)
  obtain ⟨d,hd⟩ := h (S ∪ Finset.univ.image x ∪ Finset.univ.image f)
  refine ⟨d, fun z hz => hd _ (by simp [hz]), v.map_sum_lt' hδ ?_⟩
  intro i _
  have ha := hd (x i) (by simp)
  have hb := hd (f i) (by simp)
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ zero_le) (hn i)
  exact (tay_bound (hy i) (ht i) (n i) ha hb).trans
    (pow_le_pow_of_le_one zero_le (hx i).le (Nat.le_add_right ..))

end
end TarskiAx
