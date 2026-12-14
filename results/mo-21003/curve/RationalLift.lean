import GenericTrace
import CoefficientPair

/-!
# Obtaining independent rational coefficients from the trace family
-/
open Polynomial FunctionField FunctionField.Chart
open scoped RatFunc
namespace MO21003
noncomputable section

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
  [Algebra k⟮X⟯ K] [IsScalarTower k k⟮X⟯ K]
  {p : ℚ[X][X]} {u : k} {y : K}

local notation "ι" => algebraMap k[X] k⟮X⟯

def evalPlane (k : Type) [Field k] [CharZero k] [Algebra k⟮X⟯ K] (y : K) : ℚ[X][X] →+* K :=
  (aeval (R := k⟮X⟯) y).toRingHom.comp
    ((mapRingHom (algebraMap k[X] k⟮X⟯)).comp (mapRingHom (mapRingHom (algebraMap ℚ k))))

theorem eval_parameter (Q : ℚ[X][X][X]) :
    Q.eval₂ (evalPlane k y) (algebraMap k K u) = aeval y ((liftParameter u Q).map ι) := by
  let e := (aeval (R := k⟮X⟯) y).toRingHom.comp ((mapRingHom ι).comp (liftParameter u))
  have he : eval₂RingHom (evalPlane k y) (algebraMap k K u) = e := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro f
      simp [e,evalPlane,liftParameter,map_map]
    · rw [coe_eval₂RingHom,eval₂_X]
      simp [e,liftParameter,IsScalarTower.algebraMap_apply k k⟮X⟯ K]
  exact DFunLike.congr_fun he Q

variable [FiniteDimensional k⟮X⟯ K] [Algebra.IsSeparable k⟮X⟯ K]

theorem one_lift (hu : Transcendental ℚ u)
    (hgen : IntermediateField.adjoin ℚ {u} = ⊤)
    (hm : p.Monic) (hd : 0 < p.natDegree) (hp : PlaneDegreeLE p p.natDegree)
    (hy : aeval y (chartQ p u) = 0) (hY : IntermediateField.adjoin k⟮X⟯ {y} = ⊤)
    {h : K} (hinf : InfinityLattice.AtInfinity k K h)
    (hmom : ∀ i : ℕ, ∃ r : k[X], Algebra.trace k⟮X⟯ K (h*y^i) = ι r ∧
      ∀ j, i ≤ j+1 → r.coeff j = 0) :
    ∃ (Q : ℚ[X][X][X]) (a : k), GenericAdjoint p Q ∧ LiftBound Q p.natDegree ∧
      a ≠ 0 ∧ Q.eval₂ (evalPlane k y) (algebraMap k K u) =
        algebraMap k K a * (h * aeval y (chartQ p u).derivative) := by
  choose m hm' hb using hmom
  let B := traceAdjoint (fibrePolynomial p u) m
  have hB : AdjointBound B p.natDegree := trace_adjoint_bound (fibrePolynomial_bound hp u) hb
  have hr : B.map ι = traceAdjoint (chartQ p u) (fun i => Algebra.trace k⟮X⟯ K (h*y^i)) := by
    unfold B
    rw [traceAdjoint_map ι (IsFractionRing.injective _ _),← chartQ_of_fibre]
    exact congrArg _ (funext fun i => (hm' i).symm)
  obtain ⟨D,Q,hD,he,hQ⟩ := hB.clear hgen
  refine ⟨Q,aeval u D,generic_of_trace hu hgen hm hd hy hY hinf hB hr hD he,hQ,hD,?_⟩
  rw [eval_parameter,he,Polynomial.map_mul,map_C,hr,map_mul,aeval_C,
      TraceAdjoint.at_generator h hy hY,IsScalarTower.algebraMap_apply k k⟮X⟯ K]
  rfl

/-- Clearing and descent produce two fixed coefficient polynomials. -/
theorem two_generic_adjoints [Algebra k[X] K] [IsScalarTower k k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] [IsFullConstantField k K]
    (hu : Transcendental ℚ u) (hgen : IntermediateField.adjoin ℚ {u} = ⊤)
    (hm : p.Monic) (hd : 0 < p.natDegree) (hp : PlaneDegreeLE p p.natDegree)
    (hy : aeval y (chartQ p u) = 0) (hY : IntermediateField.adjoin k⟮X⟯ {y} = ⊤)
    (hf : y ∈ ringOfIntegers k K) (hinf : tK k K * y ∈ infiniteIntegers k K)
    (ht : aeval y (chartQ p u).derivative ≠ 0) (hg : 2 ≤ genus k K) :
    ∃ (Q R : ℚ[X][X][X]) (i j : ℕ), GenericAdjoint p Q ∧ GenericAdjoint p R ∧
      LiftBound Q p.natDegree ∧ LiftBound R p.natDegree ∧ Q.coeff i ≠ 0 ∧
      ∀ a : ℚ, R.coeff j ≠ algebraMap ℚ (ℚ[X][X]) a * Q.coeff i := by
  obtain ⟨h,hli,hdata⟩ := InfinityLattice.trace_family k K hf hinf
  choose Q d hQ hb hn hw using fun b =>
    one_lift hu hgen hm hd hp hy hY (hdata b).1 (hdata b).2
  obtain ⟨b,i,b',j,h₁,h₂⟩ := coefficient_pair (evalPlane k y) u Q hg hli ht hn hw
  exact ⟨Q b,Q b',i,j,hQ b,hQ b',hb b,hb b',h₁,h₂⟩

end
end MO21003
#print axioms MO21003.one_lift
#print axioms MO21003.two_generic_adjoints
