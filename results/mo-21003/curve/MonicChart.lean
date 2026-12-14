import ShearEval
import Chart
import RiemannRoch.Genus.Ramification
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Generic fibre in a monic chart

The two rings of integers and the parameter at infinity are those of
Guanghao Li's Riemann–Roch development. On the affine chart the monic
equation gives integrality of the vertical coordinate. At infinity
the plane degree condition makes the scaled equation integral.
-/

open Polynomial FunctionField FunctionField.Chart
open scoped RatFunc

namespace MO21003
noncomputable section

def shearX (c : ℚ) : K2 :=
  algebraMap Binary K2 (MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1)

def shearY : K2 := algebraMap Binary K2 (MvPolynomial.X 1)

def shearU (f : Binary) (μ : ℚ) : base f := baseParameter f / (μ : base f)

variable {f : Binary} {c μ : ℚ} {p : ℚ[X][X]}

private theorem plane_constant (a : ℚ) :
    algebraMap Binary K2 (MvPolynomial.C a) = (a : K2) :=
  RingHom.congr_fun (Subsingleton.elim ((algebraMap Binary K2).comp MvPolynomial.C)
    (algebraMap ℚ K2)) a

private theorem shearX_eq (c : ℚ) :
    shearX c = algebraMap Binary K2 (MvPolynomial.X 0) + c * shearY := by
  rw [shearX, map_add, map_mul, plane_constant, shearY]

private theorem plane_generated {E : Type} [Field E] [Algebra E K2]
    (T : IntermediateField E K2) (hx : shearX c ∈ T) (hy : shearY ∈ T) : T = ⊤ := by
  have hx' : algebraMap Binary K2 (MvPolynomial.X 0) ∈ T := by
    rw [shearX_eq] at hx
    simpa only [add_sub_cancel_right] using T.sub_mem hx (T.mul_mem
      (SubfieldClass.ratCast_mem T c) hy)
  have hm (g : Binary) : algebraMap Binary K2 g ∈ T := by
    induction g using MvPolynomial.induction_on with
    | C a => rw [plane_constant]; exact SubfieldClass.ratCast_mem T a
    | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      apply T.mul_mem ha
      fin_cases i
      · exact hx'
      · exact hy
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective Binary z
  exact T.div_mem (hm a) (hm b)

private theorem mapped_monic {R : Type} [CommRing R] [Nontrivial R]
    (hm : p.Monic) (hd : 0 < p.natDegree) (e : ℚ[X] →+* R) (u : R) :
    (p.map e - C u).Monic := by
  apply (hm.map e).sub_of_left
  exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp ((hm.natDegree_map e).symm ▸ hd))

private theorem shear_relation (hμ : μ ≠ 0) (hs : shear c f = C (C μ) * p) :
    p.eval₂ (aeval (R := ℚ) (shearX c)).toRingHom shearY =
      algebraMap (base f) K2 (shearU f μ) := by
  have h := shear_eval_hom (algebraMap Binary K2) c f
  rw [hs, eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C] at h
  rw [shearU, map_div₀, map_ratCast]
  apply (eq_div_iff (Rat.cast_ne_zero.mpr hμ)).mpr
  rw [mul_comm, shearX_eq]
  exact h

private theorem shear_root {R : Type} [CommRing R] [Algebra (base f) R] [Algebra R K2]
    [IsScalarTower (base f) R K2]
    (hμ : μ ≠ 0) (hs : shear c f = C (C μ) * p)
    (e : ℚ[X] →+* R) (he : algebraMap R K2 (e X) = shearX c) :
    aeval shearY (p.map e - C (algebraMap (base f) R (shearU f μ))) = 0 := by
  have hm : (algebraMap R K2).comp e = (aeval (R := ℚ) (shearX c)).toRingHom := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change algebraMap R K2 (e X) = aeval (R := ℚ) (shearX c) X
    rw [he, aeval_X]
  rw [map_sub, aeval_C, ← IsScalarTower.algebraMap_apply, aeval_def, eval₂_map, hm,
    shear_relation hμ hs, sub_self]

/-- The monic equation makes the second coordinate algebraic over the
first. If the first were algebraic over the pencil field, both would be. -/
theorem shearX_transcendental (hf : ∀ a : ℚ, f ≠ MvPolynomial.C a)
    (hμ : μ ≠ 0) (hm : p.Monic) (hd : 0 < p.natDegree)
    (hs : shear c f = C (C μ) * p) : Transcendental (base f) (shearX c) := by
  intro hx
  let E := algebraicClosure (base f) K2
  have hx' : shearX c ∈ E := mem_algebraicClosure_iff.mpr hx
  let x : E := ⟨shearX c, hx'⟩
  let e := (aeval (R := ℚ) x).toRingHom
  have he : algebraMap E K2 (e X) = shearX c := by
    change algebraMap E K2 (aeval (R := ℚ) x X) = _
    rw [aeval_X]
    rfl
  have hi : IsIntegral E shearY :=
    ⟨_, mapped_monic hm hd e _, shear_root hμ hs e he⟩
  have hy : shearY ∈ E := mem_algebraicClosure_iff'.mpr (isIntegral_trans shearY hi)
  have htop := plane_generated E hx' hy
  have h : Algebra.IsAlgebraic (base f) K2 :=
    ⟨fun z => mem_algebraicClosure_iff.mp (show z ∈ E by rw [htop]; trivial)⟩
  exact zero_ne_one ((trdeg_eq_zero_iff.mpr h).symm.trans (pencil_trdeg hf))

variable {k : Type} [Field k] [CharZero k]

def chartQ (p : ℚ[X][X]) (u : k) : k⟮X⟯[X] :=
  p.map (aeval (R := ℚ) (RatFunc.X : k⟮X⟯)).toRingHom - C (algebraMap k k⟮X⟯ u)

theorem chartQ_monic (hm : p.Monic) (hd : 0 < p.natDegree) (u : k) :
    (chartQ p u).Monic := mapped_monic hm hd _ _

theorem chartQ_natDegree (hm : p.Monic) (u : k) : (chartQ p u).natDegree = p.natDegree := by
  rw [chartQ, natDegree_sub_C, hm.natDegree_map]

private def finiteQ (p : ℚ[X][X]) (u : k) : k[X][X] :=
  p.map (mapRingHom (algebraMap ℚ k)) - C (C u)

private theorem chartQ_eq (p : ℚ[X][X]) (u : k) :
    chartQ p u = (finiteQ p u).map (algebraMap k[X] k⟮X⟯) := by
  have he : (algebraMap k[X] k⟮X⟯).comp (mapRingHom (algebraMap ℚ k)) =
      (aeval (R := ℚ) (RatFunc.X : k⟮X⟯)).toRingHom := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change algebraMap k[X] k⟮X⟯ (X.map (algebraMap ℚ k)) =
      aeval (R := ℚ) (RatFunc.X : k⟮X⟯) X
    rw [map_X, RatFunc.algebraMap_X, aeval_X]
  rw [chartQ, finiteQ, Polynomial.map_sub, map_map, he, map_C,
    IsScalarTower.algebraMap_apply k k[X] k⟮X⟯ u]
  rfl

private theorem finiteQ_bound (hdeg : PlaneDegreeLE p p.natDegree) (u : k) (i : ℕ) :
    ((finiteQ p u).coeff i).natDegree ≤ p.natDegree - i := by
  rw [finiteQ, coeff_sub, coeff_map, coe_mapRingHom]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_map]
    by_cases hi : p.coeff i = 0
    · simp [hi]
    have := hdeg.natDegree_le i hi
    omega
  · rw [coeff_C]
    split <;> simp

omit [CharZero k] in
private theorem scaled_coefficient_mem (a : k[X]) (n : ℕ) (hd : a.natDegree ≤ n) :
    algebraMap k[X] k⟮X⟯ a * tRatFunc k ^ n ∈ inftyValuationSubring k := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  have hv : RatFunc.inftyValuation k (algebraMap k[X] k⟮X⟯ a) =
      WithZero.exp (a.natDegree : ℤ) := RatFunc.inftyValuation.polynomial k ha
  have ht : RatFunc.inftyValuation k (tRatFunc k) = WithZero.exp (-1 : ℤ) :=
    RatFunc.inftyValuation.X_inv k
  rw [Valuation.mem_valuationSubring_iff, map_mul, map_pow, hv, ht,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_one_iff, nsmul_eq_mul]
  omega

theorem chartQ_scale_mem (hm : p.Monic) (hdeg : PlaneDegreeLE p p.natDegree)
    (u : k) (i : ℕ) :
    ((chartQ p u).scaleRoots (tRatFunc k)).coeff i ∈ inftyValuationSubring k := by
  rw [coeff_scaleRoots, chartQ_natDegree hm, chartQ_eq, coeff_map]
  exact scaled_coefficient_mem _ _ (finiteQ_bound hdeg u i)

theorem chartQ_integral_at_infinity {K : Type} [Field K] [Algebra k⟮X⟯ K]
    (hm : p.Monic) (hd : 0 < p.natDegree) (hdeg : PlaneDegreeLE p p.natDegree)
    {u : k} {y : K} (hy : aeval y (chartQ p u) = 0) :
    tK k K * y ∈ infiniteIntegers k K := by
  let O := (inftyValuationSubring k).toSubring
  let q := (chartQ p u).scaleRoots (tRatFunc k)
  have hc : (↑q.coeffs : Set k⟮X⟯) ⊆ O := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp ha
    exact chartQ_scale_mem hm hdeg u i
  have hm' : q.Monic := (monic_scaleRoots_iff _).mpr (chartQ_monic hm hd u)
  let r := q.toSubring O hc
  have hr : r.map (algebraMap O k⟮X⟯) = q := map_toSubring q O hc
  change IsIntegral (inftyValuationSubring k) (tK k K * y)
  refine ⟨r, (monic_toSubring q O hc).mpr hm', ?_⟩
  change aeval (tK k K * y) r = 0
  rw [← aeval_map_algebraMap k⟮X⟯ _ r, hr]
  exact scaleRoots_aeval_eq_zero hy

theorem monic_chart [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
    [IsScalarTower (base f) (Polynomial (base f)) K2]
    [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
    (hμ : μ ≠ 0) (hm : p.Monic) (hd : 0 < p.natDegree)
    (hs : shear c f = C (C μ) * p) (hdeg : PlaneDegreeLE p p.natDegree)
    (hx : algebraMap (RatFunc (base f)) K2 RatFunc.X = shearX c) :
    aeval shearY (chartQ p (shearU f μ)) = 0 ∧
      IntermediateField.adjoin (RatFunc (base f)) {shearY} = ⊤ ∧
      shearY ∈ ringOfIntegers (base f) K2 ∧
      tK (base f) K2 * shearY ∈ infiniteIntegers (base f) K2 := by
  let e := mapRingHom (algebraMap ℚ (base f))
  have he : algebraMap (Polynomial (base f)) K2 (e X) = shearX c := by
    change algebraMap (Polynomial (base f)) K2 (X.map (algebraMap ℚ (base f))) = _
    rw [map_X, IsScalarTower.algebraMap_apply (Polynomial (base f)) (RatFunc (base f)) K2,
      RatFunc.algebraMap_X, hx]
  have hq : aeval shearY (finiteQ p (shearU f μ)) = 0 := shear_root hμ hs e he
  have hq' : aeval shearY (chartQ p (shearU f μ)) = 0 := by
    rw [chartQ_eq, aeval_map_algebraMap]
    exact hq
  refine ⟨hq', ?_, ?_, chartQ_integral_at_infinity hm hd hdeg hq'⟩
  · apply plane_generated (c := c)
    · rw [← hx]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.mem_adjoin_simple_self _ _
  · change IsIntegral (Polynomial (base f)) shearY
    exact ⟨finiteQ p (shearU f μ), mapped_monic hm hd e (C (shearU f μ)), hq⟩

end
end MO21003
#print axioms MO21003.shearX_transcendental
#print axioms MO21003.monic_chart
