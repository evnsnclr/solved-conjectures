import Trichotomy
import SmallRatio
import AdjointCount

/-! # A finite linear system sufficient for the pole condition -/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace MO21003
noncomputable section

variable {f : Binary} [Algebra (base f) (RatFunc ℚ)]
    {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ sp ℚ}
local notation "T" => K2 ⊗[base f] RatFunc ℚ

def polynomialValue (e : Y.Fn ≃+* T) : Binary →+* Y.Fn :=
  e.symm.toRingHom.comp ((algebraMap K2 T).comp (algebraMap Binary K2))

def parameterValue (e : Y.Fn ≃+* T) : Y.Fn :=
  e.symm (Algebra.TensorProduct.includeRight RatFunc.X)

/-- Conditions checked at each prime divisor for an adjoint polynomial p.
The parameter multiplier is only needed for the denominator polynomial. -/
def Admissible (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) (s : Y.Fn) (p : Binary) : Prop :=
  ∀ x : Y, IsDiscreteValuationRing (Y.Os x) →
    (Geometry.canonical π).Regular x (polynomialValue e p * s) ∧
    (Geometry.canonical π).Regular x (parameterValue e * (polynomialValue e p * s))

theorem poles_of_two {e : Y.Fn ≃+* T} {s : Y.Fn} (hs : s ≠ 0)
    {p q : Binary} (hp : p ≠ 0)
    (hr : algebraMap Binary K2 q / algebraMap Binary K2 p ∉ base f)
    (h₁ : Admissible (f := f) π e s p) (h₂ : Admissible (f := f) π e s q) :
    PoleCondition (f := f) π e := by
  let φ := e.symm.toRingHom.comp (algebraMap K2 T)
  let r := algebraMap Binary K2 q / algebraMap Binary K2 p
  have hne : algebraMap Binary K2 p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Binary K2)).mpr hp
  have hv : polynomialValue e p ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hne
  refine ⟨r,polynomialValue e p * s,hr,mul_ne_zero hv hs,?_⟩
  intro x hx
  refine ⟨(h₁ x hx).1,?_⟩
  intro i
  fin_cases i
  · exact (h₁ x hx).2
  · change (Geometry.canonical π).Regular x (φ r * (φ (algebraMap Binary K2 p) * s))
    rw [← mul_assoc, ← map_mul, show r * algebraMap Binary K2 p = _ from div_mul_cancel₀ _ hne]
    exact (h₂ x hx).1

/-- Given the linear conditions from a resolved pencil, regularity for
their kernel is enough to produce the three forms of the pole test. -/
theorem poles_of_linear_conditions {e : Y.Fn ≃+* T} {s : Y.Fn} (hs : s ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hd : 3 ≤ f.totalDegree) (L : Binary →ₗ[ℚ] V)
    (h : Module.finrank ℚ V + 2 ≤ (f.totalDegree - 1).choose 2)
    (good : ∀ p : Binary, p.totalDegree ≤ f.totalDegree - 3 → L p = 0 →
      Admissible (f := f) π e s p) :
    PoleCondition (f := f) π e := by
  obtain ⟨p,q,dp,dq,hp,hq,h1,h2,h3,h4⟩ := adjoint_count f hd L h
  refine poles_of_two hs hp ?_ (good p h3 h1) (good q h4 h2)
  intro hr
  obtain ⟨c,hc⟩ := small_ratio hp dp dq hr
  exact hq c hc

end
end MO21003
#print axioms MO21003.poles_of_linear_conditions
