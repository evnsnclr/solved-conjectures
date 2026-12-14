import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The standard part of unrestricted exponentiation on any ordered
exponential field satisfying the tangent inequality. Compare BG 5.4.
No definable completeness, embedding from ℝ or saturation is used. -/

noncomputable section
open ArchimedeanClass Filter
namespace TarskiDC

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

structure ExpLaws (F : K → K) : Prop where
  zero : F 0 = 1
  add : ∀ x y, F (x+y) = F x * F y
  pos : ∀ x, 0 < F x
  inc : StrictMono F
  onto : ∀ x, 0 < x → ∃ y, F y = x
  tangent : ∀ x, 1 + x ≤ F x

namespace ExpLaws
variable {F : K → K}

omit [IsOrderedRing K] in
theorem inverse (h : ExpLaws F) (x : K) : F (-x) = (F x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.add, neg_add_cancel, h.zero]

theorem mult (h : ExpLaws F) (n : ℕ) (x : K) : F (n*x) = F x ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem at_one (h : ExpLaws F) : F 1 ≤ 4 := by
  have h1 : 1 + -(1/2 : K) ≤ (F (1/2))⁻¹ := by rw [← h.inverse]; exact h.tangent _
  have h2 : F (1/2) ≤ 2 := by
    have h3 := (le_div_iff₀ (h.pos (1/2))).mp (by simpa [one_div] using h1 :
      1 + -(1/2 : K) ≤ 1 / F (1/2))
    linarith
  calc
    F 1 = F (1/2) * F (1/2) := by rw [← h.add]; congr 1; ring
    _ ≤ 2 * 2 := mul_le_mul h2 h2 (h.pos _).le (by norm_num)
    _ = 4 := by norm_num

theorem finite (h : ExpLaws F) {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) : 0 ≤ ArchimedeanClass.mk (F x) := by
  obtain ⟨n,hn⟩ := exists_nat_ge_of_mk_nonneg hx
  have hu : F x ≤ (4 : K) ^ n := calc
    F x ≤ F (n * (1:K)) := h.inc.monotone (by simpa)
    _ = F 1 ^ n := h.mult _ _
    _ ≤ _ := pow_le_pow_left₀ (h.pos _).le h.at_one _
  exact (le_min (show 0 ≤ ArchimedeanClass.mk (0:K) by simp)
    (show 0 ≤ ArchimedeanClass.mk ((4 : K)^n) by rw [mk_pow]; simp)).trans
    (min_le_mk_of_le_of_le (h.pos _).le hu)

theorem st_pow {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) (n : ℕ) : stdPart (x ^ n) = stdPart x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, stdPart_mul (by rw [mk_pow]; exact nsmul_nonneg hx _) hx, ih, pow_succ]

theorem lower (h : ExpLaws F) {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) :
    Real.exp (stdPart x) ≤ stdPart (F x) := by
  obtain ⟨m,hm⟩ := exists_nat_ge_of_mk_nonneg (x := -x) (by rwa [mk_neg])
  apply le_of_tendsto (Real.tendsto_one_add_div_pow_exp (stdPart x))
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn0
  have hnK : (0 : K) < n := Nat.cast_pos.mpr hn0
  have hnn : 0 ≤ -ArchimedeanClass.mk (n : K) := by rw [mk_natCast hn0.ne', neg_zero]
  have hf : 0 ≤ ArchimedeanClass.mk (x / n) := by rw [div_eq_mul_inv, mk_mul, mk_inv]; exact add_nonneg hx hnn
  have hbase : 0 ≤ ArchimedeanClass.mk (1 + x / n) :=
    (le_min (by simp) hf).trans (min_le_mk_add _ _)
  have hpos : 0 ≤ 1 + x / n := by
    have hn' : -x ≤ (n : K) := hm.trans (Nat.cast_le.mpr hn)
    have hdiv : (-1 : K) ≤ x / n := (le_div_iff₀ hnK).mpr (by linarith)
    linarith
  have hle : (1 + x / n) ^ n ≤ F x := calc
    _ ≤ F (x/n) ^ n := pow_le_pow_left₀ hpos (h.tangent _) _
    _ = F x := by rw [← h.mult, mul_div_cancel₀ _ hnK.ne']
  have hs := stdPart_monotoneOn
    (show 0 ≤ ArchimedeanClass.mk ((1 + x / n)^n) by rw [mk_pow]; exact nsmul_nonneg hbase n) (h.finite hx) hle
  rwa [st_pow hbase, stdPart_add (by simp) hf, stdPart_one, stdPart_div hx hnn, stdPart_natCast] at hs

theorem standard (h : ExpLaws F) {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) :
    stdPart (F x) = Real.exp (stdPart x) := by
  have hn := h.lower (x := -x) (by rwa [mk_neg])
  rw [stdPart_neg, Real.exp_neg, h.inverse, stdPart_inv] at hn
  exact le_antisymm ((inv_le_inv₀ (Real.exp_pos _) ((Real.exp_pos _).trans_le (h.lower hx))).mp hn)
    (h.lower hx)

end ExpLaws
end TarskiDC
