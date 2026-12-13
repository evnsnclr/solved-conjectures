import GapBase
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
Two height comparisons over the rationals. The second is a lower bound
for the mean of the local linear-form losses. The selected frame may
vary with the place.
-/

namespace Gap364

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

private theorem abv_nat_at_infinity (v : Place ℚ) (hv : v.IsInf) (n : ℕ) :
    v.abv (n : ℚ) = (n : ℝ) := by
  cases v with
  | inf w =>
    change w (n : ℚ) = (n : ℝ)
    exact w.map_natCast n
  | fin w => exact (Place.not_isInf_fin w hv).elim

/-- The logarithmic projective height of a tuple of positive integers at most N
is at most log N, even if the coordinates have a common factor. -/
theorem height_upper {ι : Type} [Fintype ι] {N : ℕ} (hn : 0 < N) {A : ι → ℚ}
    (ha : ∀ i, ∃ k : ℕ, A i = (k : ℚ) ∧ 0 < k ∧ k ≤ N) :
    projectiveHeight A ≤ Real.log N := by
  apply (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range A)).le
    (Gauge.hasMean_arch (Real.log N))
  intro v
  by_cases hv : v.IsInf
  · rw [Gauge.arch_eq hv]
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
    have hmax : v.abvMax A ≤ (N : ℝ) := by
      apply v.abvMax_le hN.le
      intro i
      obtain ⟨k, heq, _, hk⟩ := ha i
      rw [heq, abv_nat_at_infinity v hv k]
      exact_mod_cast hk
    -- Include an empty tuple, for which the sup is zero.
    rcases (v.abvMax_nonneg A).eq_or_lt with hz | hpos
    · rw [← hz, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)
    exact Real.log_le_log hpos hmax
  · rw [Gauge.arch_eq_zero hv]
    refine Real.log_nonpos (v.abvMax_nonneg A) (v.abvMax_le zero_le_one ?_)
    intro i
    obtain ⟨k, heq, _, _⟩ := ha i
    rw [heq]
    exact (v.isNonarchimedean hv).apply_natCast_le_one (by simp) (by simp)

/-- The archimedean product is u. At finite places the absolute value of
the product is at most |w|/|d|. The product formula turns these local
estimates into an additive saving log w - log d - log u. -/
theorem frame_lower {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ℚ) (ha : ∀ i, A i ≠ 0) (sel : Place ℚ → κ → ι)
    (u d w : ℕ) (hu : 0 < u) (hd : 0 < d) (hw : 0 < w)
    (hinf : ∀ v : Place ℚ, v.IsInf → ∏ i, A (sel v i) = (u : ℚ))
    (hfin : ∀ v : Place ℚ, ¬v.IsInf →
      v.abv (∏ i, A (sel v i)) * v.abv (d : ℚ) ≤ v.abv (w : ℚ)) :
    (Fintype.card κ : ℝ) * projectiveHeight A + Real.log w - Real.log d - Real.log u ≤
      Gauge.mean (fun v => ∑ i, lam A v (sel v i)) := by
  have hm := (((OAI.NumberTheory.ABC.hasMean_projectiveHeight
    (Set.finite_range A)).const_mul (Fintype.card κ : ℝ)).add
    (Gauge.hasMean_arch (Real.log w - Real.log d - Real.log u))).add
    ((Gauge.hasMean_log (P := Place ℚ) (d : ℚ)).sub (Gauge.hasMean_log (w : ℚ)))
  have lhs : (Fintype.card κ : ℝ) * projectiveHeight A +
      Real.log w - Real.log d - Real.log u =
      (Fintype.card κ : ℝ) * projectiveHeight A +
      (Real.log w - Real.log d - Real.log u) + ((0 : ℝ) - 0) := by ring
  rw [lhs]
  apply hm.le (light_sum_lam A sel).hasMean
  intro v
  have hp : (∑ i, Real.log (v.abv (A (sel v i)))) =
      Real.log (v.abv (∏ i, A (sel v i))) := by
    rw [map_prod, Real.log_prod (fun i _ => (v.abv.pos (ha (sel v i))).ne')]
  simp only [Gauge.abv_place, lam, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hp]
  by_cases hv : v.IsInf
  · rw [Gauge.arch_eq hv, hinf v hv, abv_nat_at_infinity v hv d,
      abv_nat_at_infinity v hv w, abv_nat_at_infinity v hv u]
    exact le_of_eq (by ring)
  · rw [Gauge.arch_eq_zero hv]
    have hprod : 0 < v.abv (∏ i, A (sel v i)) :=
      v.abv.pos (Finset.prod_ne_zero_iff.mpr fun i _ => ha (sel v i))
    have hd' : 0 < v.abv (d : ℚ) := v.abv.pos (Nat.cast_ne_zero.mpr hd.ne')
    have hs := Real.log_le_log (mul_pos hprod hd') (hfin v hv)
    rw [Real.log_mul hprod.ne' hd'.ne'] at hs
    linarith only [hs]

end Gap364
