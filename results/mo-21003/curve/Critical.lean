import Wedge
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Algebra.Polynomial.Div

/-!
# A polynomial vanishing on the critical values of a plane polynomial

On a prime containing the two partials, every derivation of the fraction
field of the quotient kills the image of f. OpenAI's field derivation
criterion makes this image algebraic. A prime disjoint from all nonzero
polynomials in f is therefore impossible.
-/

open scoped Polynomial nonZeroDivisors
open OAI.NumberTheory.Transcendence
open MvPolynomial

namespace MO21003
variable {k : Type} [Field k]

/-- A polynomial identity certifying absence of singular affine points in the fibre. -/
def AffineGood (f : MvPolynomial (Fin 2) k) (a : k) : Prop :=
  ∃ U V W, U * (f - C a) + V * pderiv 0 f + W * pderiv 1 f = 1

variable [CharZero k]

private theorem algebraic_critical {L : Type*} [Field L] [Algebra k L]
    (ρ : MvPolynomial (Fin 2) k →ₐ[k] L) (f : MvPolynomial (Fin 2) k)
    (h₀ : ρ (pderiv 0 f) = 0) (h₁ : ρ (pderiv 1 f) = 0) : IsAlgebraic k (ρ f) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
  intro D
  have he : ρ = aeval ![ρ (X 0),ρ (X 1)] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    fin_cases i <;> rfl
  have h := deriv_aeval_pair D (ρ (X 0)) (ρ (X 1)) f
  rwa [← he, h₀, h₁, zero_mul, zero_mul, add_zero] at h

private theorem polynomial_in_gradient_ideal (f : MvPolynomial (Fin 2) k) :
    ∃ q : k[X], q ≠ 0 ∧ Polynomial.aeval f q ∈ Ideal.span {pderiv 0 f,pderiv 1 f} := by
  let B := MvPolynomial (Fin 2) k
  let I : Ideal B := Ideal.span {pderiv 0 f,pderiv 1 f}
  let S : Submonoid B := (nonZeroDivisors k[X]).map (Polynomial.aeval f).toMonoidHom
  by_contra! h
  have hdis : Disjoint (I : Set B) (S : Set B) := by
    apply Set.disjoint_left.mpr
    rintro u hu ⟨q,hq,rfl⟩
    exact h q (nonZeroDivisors.ne_zero hq) hu
  obtain ⟨P,hP,hIP,hPS⟩ := Ideal.exists_le_prime_disjoint I S hdis
  let L := FractionRing (B ⧸ P)
  let ρ : B →ₐ[k] L := (IsScalarTower.toAlgHom k (B ⧸ P) L).comp (Ideal.Quotient.mkₐ k P)
  have he (u : B) : ρ u = 0 ↔ u ∈ P := by
    change algebraMap (B ⧸ P) L (Ideal.Quotient.mk P u) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ P) L), Ideal.Quotient.eq_zero_iff_mem]
  have hm (i : Fin 2) : ρ (pderiv i f) = 0 := by
    apply (he _).mpr
    apply hIP
    apply Ideal.subset_span
    fin_cases i <;> simp
  obtain ⟨q,hq,hzero⟩ := algebraic_critical ρ f (hm 0) (hm 1)
  rw [Polynomial.aeval_algHom_apply, he] at hzero
  exact Set.disjoint_left.mp hPS hzero ⟨q,mem_nonZeroDivisors_of_ne_zero hq,rfl⟩

/-- All branch values outside the zero locus of one nonzero polynomial
admit the affine certificate. -/
theorem exists_critical_polynomial (f : MvPolynomial (Fin 2) k) :
    ∃ q : k[X], q ≠ 0 ∧ ∀ a : k, q.eval a ≠ 0 → AffineGood f a := by
  obtain ⟨q,hq,h⟩ := polynomial_in_gradient_ideal f
  obtain ⟨v,w,he⟩ := Ideal.mem_span_pair.mp h
  refine ⟨q,hq,?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  have hr' := congrArg (Polynomial.aeval f) hr
  rw [map_sub, Polynomial.aeval_C, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    algebraMap_eq] at hr'
  let c : MvPolynomial (Fin 2) k := C (q.eval a)⁻¹
  refine ⟨-c * Polynomial.aeval f r, c*v, c*w, ?_⟩
  calc
    _ = c * ((v * pderiv 0 f + w * pderiv 1 f) - (f - C a) * Polynomial.aeval f r) := by ring
    _ = 1 := by
      rw [he, ← hr', sub_sub_cancel]
      unfold c
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]

end MO21003

#print axioms MO21003.exists_critical_polynomial
