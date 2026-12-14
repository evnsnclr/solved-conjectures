import Adjoints
import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion

/-!
# Check the three forms only at codimension-one points

Use the OpenAI pole criterion, without choosing a global frame. All three
conditions use the same rational section of the canonical line.
-/
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.LineBundle
open scoped TensorProduct

namespace MO21003
variable {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp ℚ)
    {f : Binary} [Algebra (base f) (RatFunc ℚ)]

def PoleCondition (e : Y.Fn ≃+* K2 ⊗[base f] RatFunc ℚ) : Prop :=
  ∃ (r : K2) (s : Y.Fn), r ∉ base f ∧ s ≠ 0 ∧
    ∀ x : Y, IsDiscreteValuationRing (Y.Os x) →
      (Geometry.canonical π).Regular x s ∧ ∀ i : Fin 2,
        (Geometry.canonical π).Regular x (e.symm (ratioPair (f := f) r i) * s)

private theorem section_of_dvr [Smooth π] (s : Y.Fn)
    (h : ∀ x : Y, IsDiscreteValuationRing (Y.Os x) → (Geometry.canonical π).Regular x s) :
    ∃ w : Y.Raw, (Geometry.canonical π).Reg w ∧ Y.atGen w = s := by
  apply regular_everywhere_iff.mp
  intro x
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing (Y.Os x) := (inferInstance : IsNoetherianRing (Y.presheaf.stalk x))
  have := Geometry.normal_of_smooth π x
  exact .of_dvr fun y _ => h y

theorem adjoints_of_poles [Smooth π] {e : Y.Fn ≃+* K2 ⊗[base f] RatFunc ℚ}
    (h : PoleCondition (f := f) π e) : Adjoints (f := f) π e := by
  obtain ⟨r,s,hr,hs,hh⟩ := h
  obtain ⟨w,hw,he⟩ := section_of_dvr π s (fun x hx => (hh x hx).1)
  refine ⟨r,w,hr,hw,he.symm ▸ hs,?_⟩
  intro i
  rw [he]
  exact section_of_dvr π _ fun x hx => (hh x hx).2 i

end MO21003
#print axioms MO21003.adjoints_of_poles
