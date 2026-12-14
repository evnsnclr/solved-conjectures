import AxGauss
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! Implicit differentiation at an algebraic point. Request accuracy on the
finitely many translated coefficients. Their derivatives are small enough
that the displacement from the chosen center has derivative no larger than
the displacement itself. -/

namespace TarskiAx
open Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x a : K} {p : K[X]}

lemma deriv_bound (H : Scale C v) (hp : p.eval x = 0)
    (hd : Dominates v x p.derivative) (hne : p.derivative.eval x ≠ 0)
    (d : Derivation C K K) (hg : ∀ i, Good χ d (p.coeff i)) : v (d x) ≤ v x := by
  have h := d.apply_eval_eq x p
  rw [hp, map_zero, smul_eq_mul] at h
  have hm := eq_neg_of_add_eq_zero_right h.symm
  apply (mul_le_mul_iff_right₀ (vpos v hne)).mp
  rw [← map_mul, hm, v.map_neg]
  change v (∑ i ∈ (d.mapCoeffs p).coeff.support, x ^ i • (d.mapCoeffs p).coeff i) ≤ _
  apply v.map_sum_le
  intro i _
  rw [d.mapCoeffs_apply, smul_eq_mul, mul_comm, map_mul]
  have he := all_terms H hp hd i
  rw [map_mul] at he
  exact le_trans (mul_le_mul_of_nonneg_right (hg i).bound zero_le) he

lemma request_bound [IsAlgClosed K] (H : Scale C v) (hc : ∀ i, p.coeff i ∈ A)
    (hp : p.eval x = 0) (hne : p.derivative.eval x ≠ 0)
    (h : ∀ b : K, p.derivative.eval b = 0 → v x < v b) :
    Request χ (A : Set K) (fun d : Derivation C K K => v (d x) ≤ v x) := by
  have hr := Request.all p.support (fun i (d : Derivation C K K) => Good χ d (p.coeff i))
    (fun i _ => Gets.mem (S := (A : Set K)) (hc i))
  refine hr.imp fun d hd => deriv_bound (χ := χ) H hp (dominates_of_roots h) hne d ?_
  intro i
  rcases eq_or_ne (p.coeff i) 0 with he|he
  · rw [he]; exact Good.zero
  exact hd i (mem_support_iff.mpr he)

omit [CharZero C] in
theorem gets_of_approximation (ha : a ∈ A) (hx : v (x - a) < v x)
    (h : Request χ (A : Set K) (fun d : Derivation C K K => v (d (x-a)) ≤ v (x-a))) :
    Gets C χ (A : Set K) x := by
  have he : v a = v x := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact hx)
  have hg : Gets C χ (A : Set K) a := .mem ha
  refine (Request.and h hg).imp fun d hd hn => ?_
  have h₁ : v (d (x-a) - χ.w x * (x-a)) < v x := by
    refine v.map_sub_lt (hd.1.trans_lt hx) ?_
    rw [map_mul]
    exact lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_right (χ.le x) (show 0 ≤ v (x-a) from zero_le)) hx
  have h₂ := hd.2.err_lt hn he.le
  convert v.map_add_lt h₁ h₂ using 2
  rw [map_sub]
  ring

end TarskiAx
