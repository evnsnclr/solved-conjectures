import VolumeBridge
import LinearCondition

/-! # Testing two polynomials by scalar Jacobian valuations -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace MO21003
noncomputable section

variable {f : Binary} [Algebra (base f) (RatFunc ℚ)]
  {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ sp ℚ}
local notation "T" => K2 ⊗[base f] RatFunc ℚ

def planeCoordinates (e : Y.Fn ≃+* T) (i : Fin 2) : Y.Fn :=
  polynomialValue e (MvPolynomial.X i)

theorem polynomialValue_injective (e : Y.Fn ≃+* T) :
    Function.Injective (polynomialValue e) :=
  (e.symm.toRingHom.comp (algebraMap K2 T)).injective.comp (IsFractionRing.injective Binary K2)

theorem planeCoordinates_independent (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) :
    letI := π.spFn.toAlgebra
    AlgebraicIndependent ℚ (planeCoordinates e) := by
  let := π.spFn.toAlgebra
  let φ := (polynomialValue e).toRatAlgHom
  have he : MvPolynomial.aeval (planeCoordinates e) = φ := by
    ext i
    exact MvPolynomial.aeval_X _ _
  rw [algebraicIndependent_iff_injective_aeval,he]
  exact polynomialValue_injective e

/-- The common factor multiplying p dx∧dy. -/
def multiplier (e : Y.Fn ≃+* T) (a : ℚ) : Y.Fn :=
  parameterValue e / polynomialValue e (f - MvPolynomial.C a)

theorem multiplier_ne_zero (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    (e : Y.Fn ≃+* T) (a : ℚ) : multiplier e a ≠ 0 := by
  apply div_ne_zero
  · let ψ := e.symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight : RatFunc ℚ →ₐ[base f] T).toRingHom
    exact (map_ne_zero_iff ψ ψ.injective).mpr RatFunc.X_ne_zero
  · exact (map_ne_zero_iff _ (polynomialValue_injective e)).mpr (sub_ne_zero.mpr (hf a))

/-- Check the two required weighted forms at each height-one point. -/
def ScalarRegular (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) (a : ℚ) (p : Binary) : Prop :=
  ∀ (x : Y) [IsDiscreteValuationRing (Y.Os x)] (u : Fin 2 → Y.Os x) (hc : π.Chart x u),
    (stalkValuation x).valuation
      ((polynomialValue e p * multiplier e a) * chartJacobian hc (planeCoordinates e)) ≤ 1 ∧
    (stalkValuation x).valuation
      ((parameterValue e * (polynomialValue e p * multiplier e a)) *
        chartJacobian hc (planeCoordinates e)) ≤ 1

theorem admissible_of_scalar {e : Y.Fn ≃+* T} {a : ℚ} {p : Binary}
    (h : Geometry.SmoothN π 2) (hr : ScalarRegular π e a p) :
    Admissible π e (multiplier e a * h.genericVolume (planeCoordinates e)) p := by
  intro x hx
  obtain ⟨u,hc⟩ := h.exists_chart x
  have hv := hr x u hc
  rw [← mul_assoc, ← mul_assoc (parameterValue e), regular_genericVolume_iff h hc,
    regular_genericVolume_iff h hc]
  exact hv

omit [Algebra (base f) (RatFunc ℚ)] in
theorem coverforms_of_scalar {a b : ℚ} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    (hab : a ≠ b) {p q : Binary} (hp : p ≠ 0)
    (dp : p.totalDegree < f.totalDegree) (dq : q.totalDegree < f.totalDegree)
    (hq : ∀ c : ℚ, q ≠ MvPolynomial.C c * p)
    (h : letI := coverAlgebra hf hab
         ∀ (Z : Scheme.{0}) [IsIntegral Z] (σ : Z ⟶ sp ℚ), Projective σ → Smooth σ →
           topologicalKrullDim Z = 2 → ∀ e : Z.Fn ≃+* K2 ⊗[base f] RatFunc ℚ,
           ScalarRegular σ e a p ∧ ScalarRegular σ e a q) : CoverForms hf hab := by
  let := coverAlgebra hf hab
  intro Z hZ σ hσ hs hd e
  have hn := smoothN_of_dim (n := 2) σ (by simpa using hd)
  have hv := genericVolume_ne_zero hn (planeCoordinates_independent σ e)
  obtain ⟨h₁,h₂⟩ := h Z σ hσ hs hd e
  refine poles_of_two (mul_ne_zero (multiplier_ne_zero hf e a) hv) hp ?_
    (admissible_of_scalar hn h₁) (admissible_of_scalar hn h₂)
  intro hr
  obtain ⟨c,hc⟩ := small_ratio hp dp dq hr
  exact hq c hc

end
end MO21003
#print axioms MO21003.coverforms_of_scalar
