import StrictTrace
import ClearAdjoint
import SpecializeAdjoint
import GenericEmbedding
import MonicChart

/-! # From the trace lattice to rational polynomials in the pencil parameter -/

open Polynomial
open scoped RatFunc
namespace MO21003
noncomputable section

variable {k L Γ : Type} [Field k] [CharZero k] [Field L] [Algebra ℚ L]
  [LinearOrderedCommGroupWithZero Γ] {p : ℚ[X][X]} {u : k}

def fibrePolynomial (p : ℚ[X][X]) (u : k) : k[X][X] :=
  p.map (mapRingHom (algebraMap ℚ k)) - C (C u)

theorem chartQ_of_fibre (p : ℚ[X][X]) (u : k) :
    chartQ p u = (fibrePolynomial p u).map (algebraMap k[X] k⟮X⟯) := by
  have he : (algebraMap k[X] k⟮X⟯).comp (mapRingHom (algebraMap ℚ k)) =
      (aeval (R := ℚ) (RatFunc.X : k⟮X⟯)).toRingHom := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change algebraMap k[X] k⟮X⟯ (X.map (algebraMap ℚ k)) =
      aeval (R := ℚ) (RatFunc.X : k⟮X⟯) X
    rw [map_X, RatFunc.algebraMap_X, aeval_X]
  rw [chartQ, fibrePolynomial, Polynomial.map_sub, map_map, he, map_C,
    IsScalarTower.algebraMap_apply k k[X] k⟮X⟯ u]
  rfl


theorem fibrePolynomial_bound (hp : PlaneDegreeLE p p.natDegree) (u : k) :
    PlaneDegreeLE (fibrePolynomial p u) p.natDegree := by
  unfold fibrePolynomial
  rw [sub_eq_add_neg]
  apply PlaneDegreeLE.add
  · intro i j h
    rw [coeff_map,coe_mapRingHom,coeff_map] at h
    exact hp i j (fun he => h (he ▸ map_zero _))
  · apply PlaneDegreeLE.neg
    intro i j h
    have := PlaneDegreeLE.cst u i j h
    omega

local notation "ι" => algebraMap k[X] k⟮X⟯

theorem mapped_fibre {x z : L} (φ : k⟮X⟯ →+* L)
    (hx : φ RatFunc.X = x) (hz : φ (RatFunc.C u) = z) (p : ℚ[X][X]) :
    (chartQ p u).map φ = member p x - C z := by
  have hh : φ.comp (aeval (R := ℚ) (RatFunc.X : k⟮X⟯)).toRingHom =
      (aeval (R := ℚ) x).toRingHom := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change φ (aeval (R := ℚ) (RatFunc.X : k⟮X⟯) X) = aeval (R := ℚ) x X
    rw [aeval_X,aeval_X,hx]
  rw [chartQ,Polynomial.map_sub,map_map,hh,map_C]
  exact congrArg (fun t => member p x - C t) hz

theorem mapped_lift {x z : L} (φ : k⟮X⟯ →+* L)
    (hx : φ RatFunc.X = x) (hz : φ (RatFunc.C u) = z) (Q : ℚ[X][X][X]) :
    ((liftParameter u Q).map ι).map φ =
      (Q.map (mapRingHom (aeval (R := ℚ) x).toRingHom)).eval (C z) := by
  let l := (mapRingHom φ).comp ((mapRingHom ι).comp (liftParameter u))
  let r := (evalRingHom (C z)).comp (mapRingHom (mapRingHom (aeval (R := ℚ) x).toRingHom))
  have he : l = r := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
        simp [l,r,liftParameter,hx]
      · simp [l,r,liftParameter]
    · simp [l,r,liftParameter,hz]
  exact DFunLike.congr_fun he Q

theorem generic_member_separable [IsAlgClosed L] (v : Valuation L Γ) {x z : L}
    (hx : 1 < v x) (hz : GenericResidue v ℚ z) (hm : p.Monic) (hd : 0 < p.natDegree) :
    (member p x - C z).Separable := by
  have hv (a : ℚ) : v (algebraMap ℚ L a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hz.trivial v a ha).le
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
  intro a
  rw [coe_aeval_eq_eval]
  by_contra! h
  have h₁ := critical_value_infinity v p hd.ne' hv (hz.le_one v) hx
    (hz _ (infinityCertificate_ne_zero hm hd.ne')) a h.2
  rw [h.1,map_zero] at h₁
  exact zero_lt_one.not_ge h₁

variable {K : Type} [Field K] [Algebra k⟮X⟯ K] [FiniteDimensional k⟮X⟯ K]
  [Algebra.IsSeparable k⟮X⟯ K] {y h : K}

theorem generic_of_trace (hu : Transcendental ℚ u)
    (hgen : IntermediateField.adjoin ℚ {u} = ⊤)
    (hm : p.Monic) (hd : 0 < p.natDegree)
    (hy : aeval y (chartQ p u) = 0) (hY : IntermediateField.adjoin k⟮X⟯ {y} = ⊤)
    (hinf : InfinityLattice.AtInfinity k K h)
    {B : k[X][X]} (hb : AdjointBound B p.natDegree)
    (hr : B.map ι = traceAdjoint (chartQ p u) (fun i => Algebra.trace k⟮X⟯ K (h*y^i)))
    {Q : ℚ[X][X][X]} {d : k} (hd' : d ≠ 0)
    (he : liftParameter u Q = C (C d) * B) : GenericAdjoint p Q := by
  intro L Δ hL hcl hal hΔ v x z hx hz
  obtain ⟨φ,hx',hz',hc⟩ := generic_embedding v hu hgen hz hx
  have hf := mapped_fibre φ hx' hz' p
  have hs : ((chartQ p u).map φ).Separable := by
    rw [hf]; exact generic_member_separable v hx hz hm hd
  let := φ.toAlgebra
  have ht := InfinityLattice.strict_of_trace k v hc (hx'.symm ▸ hx) hinf hy hY hs
  change StrictAdjoint v (φ RatFunc.X)
    ((traceAdjoint (chartQ p u) (fun i => Algebra.trace k⟮X⟯ K (h*y^i))).map φ)
    ((chartQ p u).map φ) at ht
  rw [hx',hf,← hr] at ht
  have hB : ((B.map ι).map φ).degree < p.natDegree :=
    degree_map_le.trans_lt (degree_map_le.trans_lt hb.degree_lt)
  dsimp only
  rw [← mapped_lift φ hx' hz', he,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C]
  have hzero : φ (RatFunc.C d) ≠ 0 := by
    intro he'
    have ha := hc d hd'
    rw [he',map_zero] at ha
    exact zero_ne_one ha
  constructor
  · rw [degree_C_mul (show φ (ι (C d)) ≠ 0 from hzero)]
    exact hB
  intro r hr'
  rw [eval_mul,eval_C,mul_left_comm x, map_mul]
  change v (φ (RatFunc.C d)) * _ < _
  rw [hc d hd',one_mul]
  exact ht r hr'

end
end MO21003
#print axioms MO21003.mapped_lift
#print axioms MO21003.generic_member_separable
#print axioms MO21003.generic_of_trace
