import ShearedPole
import SpecializeAdjoint
import AdjointExistence
import Realize

/-! # Specialization of generic plane adjoints outside finitely many parameters -/

open Polynomial Filter
namespace MO21003

variable {f P : Binary} {c μ a : ℚ}

theorem atInfinity_of_strict (hμ : μ ≠ 0) {p : ℚ[X][X]} (hm : p.Monic)
    (hd : p.natDegree = f.totalDegree) (he : shear c f = C (C μ) * p)
    (hP : P.totalDegree + 3 ≤ f.totalDegree)
    (h : ∀ (L Λ : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L]
      [LinearOrderedCommGroupWithZero Λ] (v : Valuation L Λ) (z u : L),
      1 < v z → GenericResidue v ℚ u →
      StrictAdjoint v z (member (shear c P) z) (member p z - C (algebraMap ℚ L (a / μ)))) :
    AtInfinity f P a := by
  intro K Γ _ _ _ V ρ
  exact sheared_pole_test ρ hμ hm hd he hP h V

theorem GenericAdjoint.atInfinity (hμ : μ ≠ 0) {p : ℚ[X][X]} (hm : p.Monic)
    (hd : p.natDegree = f.totalDegree) (he : shear c f = C (C μ) * p)
    (hP : P.totalDegree + 3 ≤ f.totalDegree)
    {Q : ℚ[X][X][X]} (h : GenericAdjoint p Q)
    {n : ℕ} (hn : Q.coeff n = shear c P)
    (ha : (infinityCertificate p).eval (a / μ) ≠ 0) :
    AtInfinity f P a := by
  apply atInfinity_of_strict hμ hm hd he hP
  intro L Λ _ _ _ _ v z u hz hu
  have ht := StrictAdjoint.affine_coeff_constant v hm (by omega) hz hu
    (Q := Q.map (mapRingHom (aeval z).toRingHom)) (fun w => h L Λ v z w hz) ha n
  rw [coeff_map, hn] at ht
  exact ht

theorem eventually_good_scaled (hμ : μ ≠ 0) {p : ℚ[X][X]} (hm : p.Monic)
    (hd : p.natDegree ≠ 0) :
    ∀ᶠ a in cofinite, (infinityCertificate p).eval (a / μ) ≠ 0 := by
  have hi : Function.Injective (fun a : ℚ => a / μ) := by
    intro a b h
    have ht := congrArg (fun z => z * μ) h
    simpa only [div_mul_cancel₀ _ hμ] using ht
  exact hi.tendsto_cofinite.eventually (eventually_good_infinity hm hd)

theorem GenericAdjoint.eventually_atInfinity (hμ : μ ≠ 0) {p : ℚ[X][X]} (hm : p.Monic)
    (hd : p.natDegree = f.totalDegree) (he : shear c f = C (C μ) * p)
    (hP : P.totalDegree + 3 ≤ f.totalDegree)
    {Q : ℚ[X][X][X]} (h : GenericAdjoint p Q)
    {n : ℕ} (hn : Q.coeff n = shear c P) :
    ∀ᶠ a in cofinite, AtInfinity f P a :=
  (eventually_good_scaled hμ hm (by omega)).mono fun _ ha =>
    h.atInfinity hμ hm hd he hP hn ha

/-- Two independent parameter coefficients give two rational adjoints.
The excluded branch parameters lie in a single finite exceptional set. -/
theorem rationalAdjoints_of_generic_coefficients
    (hμ : μ ≠ 0) {p : ℚ[X][X]} (hm : p.Monic)
    (hd : p.natDegree = f.totalDegree) (he : shear c f = C (C μ) * p)
    {Q R : ℚ[X][X][X]} (hq : GenericAdjoint p Q) (hr : GenericAdjoint p R)
    (bq : LiftBound Q p.natDegree) (br : LiftBound R p.natDegree)
    {i j : ℕ} (hn : Q.coeff i ≠ 0)
    (hne : ∀ a : ℚ, R.coeff j ≠ algebraMap ℚ (ℚ[X][X]) a * Q.coeff i) :
    RationalAdjoints f := by
  let P := realize c (Q.coeff i)
  let S := realize c (R.coeff j)
  have hs : R.coeff j ≠ 0 := by simpa using hne 0
  have hP : P.totalDegree + 3 ≤ f.totalDegree := (realize_degree (bq i) c hn).trans_eq hd
  have hS : S.totalDegree + 3 ≤ f.totalDegree := (realize_degree (br j) c hs).trans_eq hd
  have hp : shear c P = Q.coeff i := shear_realize _ _
  have ht : shear c S = R.coeff j := shear_realize _ _
  refine ⟨P, S, ?_, by omega, by omega, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hp
    exact hn hp.symm
  · intro a ha
    have hc : shear c (MvPolynomial.C a) = algebraMap ℚ (ℚ[X][X]) a :=
      RingHom.congr_fun (Subsingleton.elim ((shear c).comp MvPolynomial.C)
        (algebraMap ℚ (ℚ[X][X]))) a
    rw [ha, map_mul, hc, hp] at ht
    exact hne a ht.symm
  · refine (eventually_good_scaled hμ hm (by omega)).mono fun a ha => ?_
    exact ⟨hq.atInfinity hμ hm hd he hP hp.symm ha, hr.atInfinity hμ hm hd he hS ht.symm ha⟩

end MO21003
#print axioms MO21003.atInfinity_of_strict
#print axioms MO21003.GenericAdjoint.eventually_atInfinity
#print axioms MO21003.rationalAdjoints_of_generic_coefficients
