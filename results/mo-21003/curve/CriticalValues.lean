import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.Basic

/-!
# Universal critical-value certificate at the parameter s = 0

For a monic polynomial p(s,W) over a field of characteristic zero, use
the resultant with its derivative in W. Its first nonzero coefficient in s
excludes the bad parameter residues independently of the valued field.
-/

noncomputable section
open Polynomial
namespace MO21003

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Specialize the first variable at s. -/
def member (p : F[X][X]) (s : K) : K[X] :=
  p.map (aeval s).toRingHom

/-- In this bivariate polynomial the first variable is the parameter u,
and the second variable is s. -/
def criticalPolynomial (p : F[X][X]) (d : ℕ) : F[X][X] :=
  let ι := mapRingHom (C : F →+* F[X])
  resultant (p.derivative.map ι) (p.map ι - C (C X * X ^ d))
    p.derivative.natDegree p.natDegree

theorem eval_criticalPolynomial (p : F[X][X]) (d : ℕ) (u s : K) :
    aevalAeval u s (criticalPolynomial p d) =
    resultant (member p s).derivative (member p s - C (u * s ^ d))
      p.derivative.natDegree p.natDegree := by
  let e := (aevalAeval (R := F) u s).toRingHom
  let ι := mapRingHom (C : F →+* F[X])
  have he : e.comp ι = (aeval s).toRingHom := by
    ext <;> simp [e, ι]
  change e (resultant _ _ _ _) = _
  rw [← resultant_map_map, Polynomial.map_sub, map_map, map_map, he, Polynomial.map_C]
  have et : e (C X * X ^ d) = u * s ^ d := by simp [e]
  rw [et, ← derivative_map]
  rfl

theorem criticalPolynomial_vanishes (p : F[X][X]) (hd : p.natDegree ≠ 0)
    (d : ℕ) (u s a : K) (ha : (member p s).derivative.eval a = 0)
    (h : (member p s).eval a = u * s ^ d) :
    aevalAeval u s (criticalPolynomial p d) = 0 := by
  rw [eval_criticalPolynomial]
  have h1 : (member p s).derivative.natDegree ≤ p.derivative.natDegree := by
    unfold member
    rw [derivative_map]
    exact natDegree_map_le
  have h2 : (member p s - C (u * s ^ d)).natDegree ≤ p.natDegree :=
    natDegree_sub_C.trans_le natDegree_map_le
  obtain ⟨A, B, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant _ _ h1 h2 (.inr hd)
  have hh := congrArg (eval a) he
  simpa only [eval_add, eval_mul, eval_sub, eval_C, ha, h, sub_self,
    zero_mul, zero_add] using hh.symm

theorem criticalPolynomial_ne_zero [CharZero F] (p : F[X][X]) (hm : p.Monic)
    (hd : p.natDegree ≠ 0) (d : ℕ) :
    criticalPolynomial p d ≠ 0 := by
  let L := AlgebraicClosure F
  let q := member p (1 : L)
  have hq : q.natDegree = p.natDegree := hm.natDegree_map _
  have hq' : q.derivative.natDegree = p.derivative.natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hq]
  have hqn : q.derivative ≠ 0 := derivative_ne_zero.mpr (by rwa [hq])
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (q.derivative.roots.map q.eval).toFinset
  have hprod : (q.derivative.roots.map (q - C u).eval).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro ha
    obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp ha
    apply hu
    rw [eval_sub, eval_C, sub_eq_zero] at he
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨a, ha, he⟩)
  intro hz
  have he := eval_criticalPolynomial p d u (1 : L)
  rw [hz, map_zero, one_pow, mul_one, ← hq', ← hq] at he
  change 0 = resultant q.derivative (q - C u) _ _ at he
  rw [resultant_eq_prod_eval _ _ _ natDegree_sub_C.le (IsAlgClosed.splits _)] at he
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hqn)) hprod he.symm


variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private theorem congruent_poly {R : Type*} [CommRing R]
    (e f : R[X] →+* K) (h : ∀ a, v (e (C a)) ≤ 1 ∧ v (e (C a) - f (C a)) < 1)
    (h1 : v (e X) ≤ 1) (h2 : v (f X) ≤ 1) (h3 : v (e X - f X) < 1)
    (p : R[X]) :
    v (e p) ≤ 1 ∧ v (e p - f p) < 1 := by
  induction p using Polynomial.induction_on with
  | C a => exact h a
  | add p q hp hq =>
    rw [map_add e, map_add f, add_sub_add_comm]
    exact ⟨v.map_add_le hp.1 hq.1, v.map_add_lt hp.2 hq.2⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul e, map_mul f]
    constructor
    · rw [v.map_mul]
      exact (mul_le_of_le_one_right zero_le h1).trans ih.1
    let t := C a * X ^ n
    rw [← sub_add_sub_cancel _ (e t * f X), ← mul_sub, ← sub_mul]
    apply v.map_add_lt
    · rw [v.map_mul]
      exact (mul_le_of_le_one_left zero_le ih.1).trans_lt h3
    rw [v.map_mul]
    exact (mul_le_of_le_one_right zero_le h2).trans_lt ih.2

private theorem congruent_bivariate (hF : ∀ a, v (algebraMap F K a) ≤ 1)
    {c u s : K} (hu : v u ≤ 1) (hs : v s < 1) (hc : v (c - u) < 1)
    (p : F[X][X]) :
    v (aevalAeval c s p - aevalAeval u 0 p) < 1 := by
  have h1 : v c ≤ 1 := by
    rw [← sub_add_cancel c u]
    exact v.map_add_le hc.le hu
  suffices H : ∀ a : F[X], v (aeval c a) ≤ 1 ∧ v (aeval c a - aeval u a) < 1 by
    exact (congruent_poly v (aevalAeval c s).toRingHom (aevalAeval u 0).toRingHom
      (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalAeval_C] using H)
      (by simpa using hs.le) (by simp) (by simpa using hs) p).2
  exact congruent_poly v (aeval c).toRingHom (aeval u).toRingHom
    (by intro a; simpa using hF a) (by simpa using h1) (by simpa using hu) (by simpa using hc)

/-- Remove the common factor supported on s = 0 before specializing. -/
def atZero (D : F[X][X]) : F[X] :=
  (D /ₘ (X - C 0) ^ D.rootMultiplicity 0).eval 0

/-- A single polynomial whose nonzero values modulo the valuation ideal
certify the uniform lower bound on the critical values. -/
def criticalCertificate (p : F[X][X]) (d : ℕ) : F[X] :=
  atZero (criticalPolynomial p d)

theorem criticalCertificate_ne_zero [CharZero F] (p : F[X][X]) (hm : p.Monic)
    (hd : p.natDegree ≠ 0) (d : ℕ) : criticalCertificate p d ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero 0 (criticalPolynomial_ne_zero p hm hd d)

private theorem certificate_excludes (hF : ∀ a, v (algebraMap F K a) ≤ 1)
    {c u s : K} (hu : v u ≤ 1) (hs : v s < 1) (hs0 : s ≠ 0)
    (D : F[X][X]) (hD : v (aeval u (atZero D)) = 1)
    (hz : aevalAeval c s D = 0) : 1 ≤ v (c - u) := by
  by_contra! hc
  let Q := D /ₘ (X - C 0) ^ D.rootMultiplicity 0
  have he : (X - C 0) ^ D.rootMultiplicity 0 * Q = D :=
    pow_mul_divByMonic_rootMultiplicity_eq D 0
  have hq : aevalAeval c s Q = 0 := by
    rw [← he, map_mul, map_pow, map_sub, map_zero, map_zero, sub_zero, aevalAeval_Y] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs0)
  have h0 : aevalAeval u (0 : K) Q = aeval u (atZero D) := by
    change aevalAeval u (0 : K) Q = aeval u (Q.eval 0)
    rw [← coeff_zero_eq_eval_zero]
    conv_lhs => rw [← divX_mul_X_add Q, map_add, map_mul, aevalAeval_Y, mul_zero, zero_add,
      aevalAeval_C]
  have ht := congruent_bivariate v hF hu hs hc Q
  rw [hq, h0, zero_sub, v.map_neg, hD] at ht
  exact lt_irrefl _ ht

theorem critical_value_bound (p : F[X][X]) (hd : p.natDegree ≠ 0)
    (d : ℕ) (hF : ∀ a, v (algebraMap F K a) ≤ 1)
    {u s : K} (hu : v u ≤ 1) (hs : v s < 1) (hs0 : s ≠ 0)
    (hgood : v (aeval u (criticalCertificate p d)) = 1) (a : K)
    (ha : (member p s - C (u * s ^ d)).derivative.eval a = 0) :
    v (s ^ d) ≤ v ((member p s - C (u * s ^ d)).eval a) := by
  have hs' := pow_ne_zero d hs0
  let c := (member p s).eval a / s ^ d
  have he : (member p s).eval a = c * s ^ d := (div_mul_cancel₀ _ hs').symm
  rw [map_sub, derivative_C, sub_zero] at ha
  have heq := criticalPolynomial_vanishes p hd d c s a ha he
  have h := certificate_excludes v hF hu hs hs0 _ hgood heq
  rw [eval_sub, eval_C, he, ← sub_mul, v.map_mul]
  simpa using mul_le_mul_left h (v (s ^ d))


/-- For the original affine coordinates with |x| > 1 we use the leading
coefficient in x and keep the original y-coordinate unchanged. -/
def infinityCertificate (p : F[X][X]) : F[X] :=
  (criticalPolynomial p 0).leadingCoeff

theorem infinityCertificate_ne_zero [CharZero F] {p : F[X][X]} (hm : p.Monic)
    (hd : p.natDegree ≠ 0) : infinityCertificate p ≠ 0 :=
  leadingCoeff_ne_zero.mpr (criticalPolynomial_ne_zero p hm hd 0)

private theorem aevalAeval_as_eval₂ (c s : K) (D : F[X][X]) :
    aevalAeval c s D = D.eval₂ (aeval c).toRingHom s := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y,
      eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    rfl

private theorem infinity_excludes (hF : ∀ a, v (algebraMap F K a) ≤ 1)
    {c u x : K} (hu : v u ≤ 1) (hx : 1 < v x)
    (D : F[X][X]) (hD : v (aeval u D.leadingCoeff) = 1)
    (hz : aevalAeval c x D = 0) : 1 ≤ v (c - u) := by
  by_contra! hc
  have h0 : x ≠ 0 := v.pos_iff.mp (zero_lt_one.trans hx)
  let := invertibleOfNonzero h0
  have hz' : aevalAeval c x⁻¹ D.reverse = 0 := by
    rw [aevalAeval_as_eval₂] at hz ⊢
    rw [← invOf_eq_inv, eval₂_reverse_eq_zero_iff]
    exact hz
  have hs : v x⁻¹ < 1 := by rwa [map_inv₀, inv_lt_one₀ (v.pos_iff.mpr h0)]
  have ht := congruent_bivariate v hF hu hs hc D.reverse
  have hd : aevalAeval u 0 D.reverse = aeval u D.leadingCoeff := by
    conv_lhs => rw [← divX_mul_X_add D.reverse, map_add, map_mul, aevalAeval_Y, mul_zero,
      zero_add, aevalAeval_C, coeff_zero_reverse]
  rw [hz', hd, zero_sub, v.map_neg, hD] at ht
  exact lt_irrefl _ ht

theorem critical_value_infinity (p : F[X][X]) (hd : p.natDegree ≠ 0)
    (hF : ∀ a, v (algebraMap F K a) ≤ 1)
    {u x : K} (hu : v u ≤ 1) (hx : 1 < v x)
    (hgood : v (aeval u (infinityCertificate p)) = 1) (a : K)
    (ha : (member p x - C u).derivative.eval a = 0) :
    1 ≤ v ((member p x - C u).eval a) := by
  rw [map_sub, derivative_C, sub_zero] at ha
  have heq := criticalPolynomial_vanishes p hd 0 ((member p x).eval a) x a ha (by simp)
  rw [eval_sub, eval_C]
  exact infinity_excludes v hF hu hx _ hgood heq

#print axioms criticalCertificate_ne_zero
#print axioms critical_value_bound
#print axioms infinityCertificate_ne_zero
#print axioms critical_value_infinity
end MO21003
