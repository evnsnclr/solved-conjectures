import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

/-!
# A pair of coefficients independent over the rationals

If every coefficient were a rational multiple of a single coefficient,
evaluating the parameter in k would put every result on one k-line.
-/

open Polynomial
namespace MO21003

variable {k M R : Type*} [Field k] [CharZero k] [Field M] [Algebra k M]
    [CommRing R] [Algebra ℚ R]

private theorem eval_on_line (φ : R →+* M) (u : k) {p : R[X]} {c : R}
    (hc : ∀ i, ∃ a : ℚ, p.coeff i = algebraMap ℚ R a * c) :
    ∃ r : k, p.eval₂ φ (algebraMap k M u) = algebraMap k M r * φ c := by
  choose a ha using hc
  have hφ (s : ℚ) : φ (algebraMap ℚ R s) = algebraMap k M (algebraMap ℚ k s) :=
    DFunLike.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ R))
      ((algebraMap k M).comp (algebraMap ℚ k))) s
  refine ⟨∑ i ∈ p.support, algebraMap ℚ k (a i) * u ^ i, ?_⟩
  rw [eval₂_eq_sum, Polynomial.sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, map_mul, hφ, map_mul, map_pow, mul_right_comm]

theorem coefficient_pair {g : ℕ} (φ : R →+* M) (u : k) (Q : Fin g → R[X]) (hg : 2 ≤ g)
    {h : Fin g → M} (hi : LinearIndependent k h) {t : M} (ht : t ≠ 0)
    {d : Fin g → k} (hd : ∀ b, d b ≠ 0)
    (hw : ∀ b, (Q b).eval₂ φ (algebraMap k M u) = algebraMap k M (d b) * (h b * t)) :
    ∃ b i b' i', (Q b).coeff i ≠ 0 ∧
      ∀ a : ℚ, (Q b').coeff i' ≠ algebraMap ℚ R a * (Q b).coeff i := by
  let b₀ : Fin g := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hg⟩
  let b₁ : Fin g := ⟨1,hg⟩
  have hb : b₀ ≠ b₁ := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hn (b : Fin g) : (Q b).eval₂ φ (algebraMap k M u) ≠ 0 := by
    rw [hw]
    exact mul_ne_zero (_root_.map_ne_zero _ |>.mpr (hd b)) (mul_ne_zero (hi.ne_zero b) ht)
  obtain ⟨i,hi₀⟩ : ∃ i, (Q b₀).coeff i ≠ 0 := by
    by_contra! he
    have hq : Q b₀ = 0 := by ext i; rw [he,coeff_zero]
    exact hn b₀ (by rw [hq,eval₂_zero])
  by_contra! he
  have hline (b : Fin g) := eval_on_line φ u (p := Q b) (c := (Q b₀).coeff i)
    (fun j => he b₀ i b j hi₀)
  obtain ⟨r₀,e₀⟩ := hline b₀
  obtain ⟨r₁,e₁⟩ := hline b₁
  have hr : r₀ ≠ 0 := fun he => hn b₀ (by rw [e₀,he,map_zero,zero_mul])
  apply hb
  symm
  apply hi.eq_of_smul_apply_eq_smul_apply (r₀ * d b₁) (r₁ * d b₀) _ _
    (mul_ne_zero hr (hd b₁))
  apply mul_right_cancel₀ ht
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  rw [← hw, ← hw, e₀, e₁, mul_left_comm]

end MO21003

#print axioms MO21003.coefficient_pair
