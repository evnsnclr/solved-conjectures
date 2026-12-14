import BuchiFinish
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring

/-!
# Integer quadratics in Pasten's exceptional family

Hector Pasten, *Powerful values of polynomials and a conjecture of Vojta*,
author manuscript dated 2012-12-19, p. 1 and Theorem 2.1 on pp. 3–4.
For the number field ℚ and n = μ = 2 the theorem uses 2n² + 9n + 1 = 27
distinct marks. Here the marks are 0 through 26.

This supplement isolates the transfer from finiteness. Pasten's theorem
assumes his Conjecture 1.4. Finiteness is an explicit premise below.
The main Büchi proof does not import this supplement.
-/

set_option autoImplicit false

namespace Buchi.Pasten

open Polynomial

/-- Every prime divisor occurs to at least the second power. This tests both
signs of integer primes and permits negative values, units and zero. -/
def Powerful (z : ℤ) : Prop := ∀ p : ℤ, Prime p → p ∣ z → p ^ 2 ∣ z

theorem powerful_zero : Powerful 0 := fun _ _ _ ↦ dvd_zero _

theorem powerful_of_isSquare {z : ℤ} (hz : IsSquare z) : Powerful z := by
  obtain ⟨y, rfl⟩ := hz
  intro p hp h
  rw [← sq] at h ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

/-- Integer coefficient restriction, using the quadratic discriminant test. -/
def integerQuadratics : Set (Polynomial ℤ) :=
  {F | F.Monic ∧ F.degree = 2 ∧ F.discr ≠ 0 ∧
    ∀ n ∈ Finset.range 27, Powerful (F.eval (n : ℤ))}

/-- The polynomial associated to a pair `(x,a)` is `(X + x)² + a`. -/
noncomputable def quadratic (p : ℤ × ℤ) : Polynomial ℤ :=
  C 1 * X ^ 2 + C (2 * p.1) * X + C (p.1 ^ 2 + p.2)

theorem quadratic_monic (p : ℤ × ℤ) : (quadratic p).Monic :=
  leadingCoeff_quadratic one_ne_zero

theorem quadratic_degree (p : ℤ × ℤ) : (quadratic p).degree = 2 :=
  degree_quadratic one_ne_zero

theorem quadratic_eval (p : ℤ × ℤ) (t : ℤ) :
    (quadratic p).eval t = (p.1 + t) ^ 2 + p.2 := by
  simp [quadratic]
  ring

theorem quadratic_discr (p : ℤ × ℤ) : (quadratic p).discr = -4 * p.2 := by
  rw [discr_of_degree_eq_two (quadratic_degree p)]
  simp only [quadratic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

theorem quadratic_injective : Function.Injective quadratic := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  have hx := congrArg (fun F : Polynomial ℤ ↦ F.coeff 1) h
  have ha := congrArg Polynomial.discr h
  simp only [quadratic_discr] at ha
  simp only [quadratic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hx
  norm_num at hx
  exact Prod.ext (by omega) (by omega)

theorem quadratic_mem {p : ℤ × ℤ} (hp : p ∈ B27) : quadratic p ∈ integerQuadratics := by
  refine ⟨quadratic_monic p, quadratic_degree p, ?_, ?_⟩
  · rw [quadratic_discr]
    exact mul_ne_zero (by decide) hp.1
  · intro n hn
    rw [quadratic_eval]
    exact powerful_of_isSquare (hp.2 n hn)

theorem finite_B27_of_finite_integerQuadratics (h : integerQuadratics.Finite) : B27.Finite :=
  (h.preimage quadratic_injective.injOn).subset fun _ hp ↦ quadratic_mem hp

/-- Over ℚ, a positive prime valuation reads off the exponent in the reduced
numerator. At zero the numerator is zero. Squarefreeness excludes all repeated
irreducible factors over ℚ, including repeated linear factors. -/
def rationalQuadratics : Set (Polynomial ℚ) :=
  {F | F.Monic ∧ F.degree = 2 ∧ Squarefree F ∧
    ∀ n ∈ Finset.range 27, Powerful (F.eval (n : ℚ)).num}

private theorem squarefree_of_discr_ne {F : Polynomial ℚ} (hm : F.Monic)
    (hd : F.degree = 2) (hΔ : F.discr ≠ 0) : Squarefree F := by
  have hpos : 0 < F.degree := by rw [hd]; decide
  apply Separable.squarefree
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, _root_.isUnit_iff_ne_zero,
    natDegree_derivative, resultant_deriv hpos]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (by rw [hm.leadingCoeff]; decide)) hΔ

theorem map_mem_rationalQuadratics {F : Polynomial ℤ} (hF : F ∈ integerQuadratics) :
    F.map (Int.castRingHom ℚ) ∈ rationalQuadratics := by
  obtain ⟨hm, hd, hΔ, htests⟩ := hF
  let ι := Int.castRingHom ℚ
  have hi : Function.Injective ι := Int.cast_injective
  have hd' : (F.map ι).degree = 2 := (degree_map_eq_of_injective hi F).trans hd
  refine ⟨hm.map ι, hd', squarefree_of_discr_ne (hm.map ι) hd' ?_, ?_⟩
  · have hmap : (F.map ι).discr = ι F.discr := by
      rw [discr_of_degree_eq_two hd', discr_of_degree_eq_two hd]
      simp [coeff_map]
    rw [hmap]
    exact (map_ne_zero_iff ι hi).mpr hΔ
  · intro n hn
    have hn' : (n : ℚ) = ι (n : ℤ) := by simp [ι]
    rw [hn', eval_map_apply]
    simpa only [ι, Int.coe_castRingHom, Rat.num_intCast] using htests n hn

/-- Finiteness for the full rational family passes to the integer restriction
through injectivity of coefficient extension. -/
theorem finite_B27_of_finite_rationalQuadratics (h : rationalQuadratics.Finite) : B27.Finite := by
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  apply finite_B27_of_finite_integerQuadratics
  exact (h.preimage (Polynomial.map_injective _ hi).injOn).subset
    fun _ hF ↦ map_mem_rationalQuadratics hF

end Buchi.Pasten
