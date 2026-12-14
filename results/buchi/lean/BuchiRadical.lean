import BuchiForms
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# Charging the truncated radical

At a finite place every integral coordinate has absolute value at most one.
A nonunit square costs at least two value-group steps. The only other
possible nonunit, the linear coefficient, is always in the selected frame.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

private lemma small (v : FinPlace ℚ) (n : ℤ) : v.abv (n : ℚ) ≤ 1 :=
  v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv)
    (map_neg_eq_map v.abv)

private lemma one_step (v : FinPlace ℚ) {z : ℚ} (hz : z ≠ 0) (h : v.abv z < 1) :
    step v.place ≤ -Real.log (v.abv z) := by
  rw [step_eq_log, v.abv_eq_step hz, Real.log_zpow]
  rw [v.abv_eq_step hz, ← zpow_zero v.step, zpow_lt_zpow_iff_right₀ v.one_lt_step] at h
  have h' : ((WithZero.log (v.valuation ℚ z) : ℤ) : ℝ) ≤ -1 := by
    exact_mod_cast (show WithZero.log (v.valuation ℚ z) ≤ -1 by omega)
  have hh := mul_le_mul_of_nonneg_right h' (Real.log_pos v.one_lt_step).le
  linarith only [hh]

private lemma two_steps (v : FinPlace ℚ) {n : ℤ} (hs : IsSquare n)
    (hn : (n : ℚ) ≠ 0) (h : v.abv (n : ℚ) < 1) :
    2 * step v.place ≤ -Real.log (v.abv (n : ℚ)) := by
  obtain ⟨y, rfl⟩ := hs
  rw [Int.cast_mul] at hn h ⊢
  have hy := left_ne_zero_of_mul hn
  rw [map_mul] at h ⊢
  have hy' : v.abv (y : ℚ) < 1 := by
    by_contra! hx
    exact h.not_ge (one_le_mul_of_one_le_of_one_le hx hx)
  rw [Real.log_mul (v.abv.pos hy).ne' (v.abv.pos hy).ne']
  linarith only [one_step v hy hy']

theorem charge_radical {b c : ℤ} (hn : ∀ r, point b c r ≠ 0)
    (sq : ∀ i, IsSquare (val b c (mark i))) (v : Place ℚ) (m : Mark)
    (hm : ∀ i, lam (point b c) v (mark i) ≤ lam (point b c) v (mark m)) :
    2 * localRad (point b c) v ≤
      2 * lam (point b c) v (some none) + lam (point b c) v (mark m) := by
  have hb := lam_nonneg hn v (some none)
  have hmax := lam_nonneg hn v (mark m)
  by_cases hall : ∀ i, v.abv (point b c i) = 1
  · rw [localRad_eq_zero (fun i j => (hall i).trans (hall j).symm)]
    linarith only [hb, hmax]
  push Not at hall
  obtain ⟨r,hr⟩ := hall
  cases v with
  | inf w => rw [localRad_inf]; linarith only [hb,hmax]
  | fin w =>
    have hunit : (Place.fin w).abvMax (point b c) = 1 := by
      apply le_antisymm
      · exact (Place.fin w).abvMax_le zero_le_one (fun i => small w (val b c i))
      · simpa [point, val] using
          (Place.fin w).le_abvMax (Set.finite_range (point b c)) none
    have hsmall := (small w (val b c r)).lt_of_ne hr
    have hrad := localRad_le (point b c) (Place.fin w)
    rcases r with _ | (_ | i)
    · simp [point,val] at hr
    · have h := one_step w (hn (some none)) hsmall
      rw [lam, hunit, Real.log_one, zero_sub, Place.abv_fin]
      linarith only [hrad,h,hmax]
    · have h := two_steps w (sq i) (hn (mark i)) hsmall
      have h' := hm i
      rw [lam, hunit, Real.log_one, zero_sub, Place.abv_fin] at h'
      exact (mul_le_mul_of_nonneg_left hrad (by norm_num : (0:ℝ) ≤ 2)).trans
        ((h.trans h').trans (le_add_of_nonneg_left (by positivity)))

end
end Buchi.Forms
