import Primitive
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Small plane ratios outside the pencil field

A reduced numerator and denominator in ℚ[T] stay coprime under T ↦ f.
Their images divide the plane numerator and denominator respectively.
A polynomial in f of degree strictly below the degree of f is constant,
since subtracting its constant term gives a multiple of f.
-/

open Polynomial
namespace MO21003
noncomputable section

variable {f p q : Binary}

/-- Divisibility by a polynomial in the parameter and a strict degree bound
force the divisor to be constant. -/
private theorem small_divisor (hp : p ≠ 0) (dp : p.totalDegree < f.totalDegree)
    (P : ℚ[X]) (hd : aeval f P ∣ p) : ∃ c : ℚ, aeval f P = MvPolynomial.C c := by
  refine ⟨P.coeff 0, sub_eq_zero.mp ?_⟩
  have hX : X ∣ P - C (P.coeff 0) := X_dvd_iff.mpr (by simp)
  have hdiv := aeval_dvd f hX
  rw [aeval_X, map_sub, aeval_C, MvPolynomial.algebraMap_eq] at hdiv
  by_contra hn
  have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdiv hn
  have hlt := lt_of_le_of_lt (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hp) dp
  rw [sub_eq_add_neg, ← map_neg] at hle
  have hle' := hle.trans (MvPolynomial.totalDegree_add _ _)
  rw [MvPolynomial.totalDegree_C, max_eq_left (Nat.zero_le _)] at hle'
  exact hlt.not_ge hle'

/-- Cancel the univariate gcd before applying Bézout in the plane ring. -/
private theorem reduced_relation (φ : ℚ[X] →+* Binary) (r s : ℚ[X])
    (hs : φ s ≠ 0) (h : q * φ s = φ r * p) :
    ∃ R S : ℚ[X], φ S ≠ 0 ∧ IsCoprime (φ R) (φ S) ∧ q * φ S = φ R * p := by
  have hs' : s ≠ 0 := fun e => hs (by rw [e, map_zero])
  let d := GCDMonoid.gcd r s
  have hd : d ≠ 0 := gcd_ne_zero_of_right hs'
  have hr : d * (r / d) = r := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left _ _)
  have ht : d * (s / d) = s := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right _ _)
  have hn : φ d * φ (s / d) ≠ 0 := by rw [← map_mul, ht]; exact hs
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
  refine ⟨r / d, s / d, h₂, (isCoprime_div_gcd_div_gcd hs').map φ, ?_⟩
  apply mul_left_cancel₀ h₁
  rw [mul_left_comm, ← map_mul, ht, ← mul_assoc, ← map_mul, hr]
  exact h

/-- Two forms of degree strictly below the pencil degree have ratio in
ℚ(f) only if they are proportional over ℚ. -/
theorem small_ratio (hp : p ≠ 0) (dp : p.totalDegree < f.totalDegree)
    (dq : q.totalDegree < f.totalDegree)
    (h : algebraMap Binary K2 q / algebraMap Binary K2 p ∈ base f) :
    ∃ c : ℚ, q = MvPolynomial.C c * p := by
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp h
  rw [aeval_algebraMap_apply, aeval_algebraMap_apply] at he
  have hinj := IsFractionRing.injective Binary K2
  have hp' := (map_ne_zero_iff _ hinj).mpr hp
  have hq' := (map_ne_zero_iff _ hinj).mpr hq
  have hs : algebraMap Binary K2 (aeval f s) ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he
    exact div_ne_zero hq' hp' he
  have hc := (div_eq_div_iff hp' hs).mp he
  rw [← map_mul, ← map_mul] at hc
  obtain ⟨R, S, hS, hcop, hrel⟩ := reduced_relation (p := p) (q := q)
    (aeval (R := ℚ) f).toRingHom r s ((map_ne_zero_iff _ hinj).mp hs) (hinj hc)
  have hdq : aeval f R ∣ q := hcop.dvd_of_dvd_mul_right (by rw [hrel]; exact dvd_mul_right _ _)
  have hdp : aeval f S ∣ p := hcop.symm.dvd_of_dvd_mul_left (by rw [← hrel]; exact dvd_mul_left _ _)
  obtain ⟨a, ha⟩ := small_divisor hq dq R hdq
  obtain ⟨b, hb⟩ := small_divisor hp dp S hdp
  change q * aeval f S = aeval f R * p at hrel
  change aeval f S ≠ 0 at hS
  rw [ha, hb] at hrel
  rw [hb] at hS
  have hb' : b ≠ 0 := fun e => hS (by rw [e, map_zero])
  refine ⟨a / b, mul_right_cancel₀ hS ?_⟩
  rw [hrel, mul_right_comm, ← map_mul, div_mul_cancel₀ a hb']

end
end MO21003

#print axioms MO21003.small_ratio
