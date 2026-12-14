import Ratio
import Pullback
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties

/-!
# A three-section criterion for the surface in the fourth-power argument

Use OpenAI's canonical bundle and ratio field. If two section ratios form
a transcendence basis, the full function field is algebraic over the
ratio field. OpenAI's bigness criterion gives the required general type.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open OAI.NumberTheory.Vojta
namespace MO21003
noncomputable section

/-- The proposed adjunction construction only needs three regular canonical
forms, with two generically independent ratios. -/
def CanonicalRatios {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp ℚ) : Prop :=
  letI := π.spFn.toAlgebra
  let L := Geometry.canonical π
  ∃ (s : Y.Raw) (w : Fin 2 → Y.Raw) (x : Fin 2 → Y.Fn),
    L.Reg s ∧ Y.atGen s ≠ 0 ∧ (∀ i, L.Reg (w i)) ∧
    (∀ i, Y.atGen (w i) = x i * Y.atGen s) ∧ IsTranscendenceBasis ℚ x

theorem big_canonical {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp ℚ)
    [IsProper π] (h : CanonicalRatios π) : Geometry.Big (Geometry.canonical π) := by
  let := π.spFn.toAlgebra
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨s,w,x,hs,h0,hw,he,hb⟩ := h
  refine Geometry.big_of_isAlgebraic (Geometry.eff_iff_atGen.mpr ⟨s, hs, h0⟩).qEff
    (algebraic_over_ratios _ x hb ?_)
  intro i
  refine ⟨1,s,w i,?_,?_,h0,he i⟩
  · rwa [pow_one]
  · rw [pow_one]; exact hw i

theorem general_type_of_ratios {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ sp ℚ) [Smooth π] (hp : Projective π) (h : CanonicalRatios π) :
    GeneralType π ∅ := by
  have hproj := (Comparison.projective_iff _).mp hp
  have := IsProjective.isProper π
  obtain ⟨snc,e⟩ := (Geometry.logMeaning π).empty
  apply (Comparison.generalType_iff π isClosed_empty).mpr
  refine ⟨Y, 𝟙 Y, ⟨inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · rw [Category.id_comp]; exact hproj
  · exact ⟨Y, 𝟙 Y, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · rw [Category.id_comp, Set.preimage_empty]
    exact snc
  · rw [Category.id_comp, Set.preimage_empty]
    exact e.big_iff.mpr (big_canonical π h)

/-- This is data solely about a base change. The scheme S carries the
pencil u. The finite cover c of its base is required to have the stated
rational formula, and its pullback is smooth with three canonical forms. -/
def AdjointCover (f : Binary) (g : RatFunc ℚ) : Prop :=
  ∃ (S B T : Scheme.{0}) (j : sp Binary ⟶ S) (u : S ⟶ B) (c : T ⟶ B)
    (v : ℚ → (sp ℚ ⟶ B)) (w : ℚ → (sp ℚ ⟶ T)) (π : pullback u c ⟶ sp ℚ),
    IsDominant j ∧ IsFinite c ∧ (∀ p, affinePoint p ≫ j ≫ u = v (atPair f p)) ∧
    (∀ᶠ t in (cofinite : Filter ℚ), w t ≫ c = v (ev t g)) ∧
    Smooth π ∧ Projective π ∧ 0 < topologicalKrullDim (pullback u c : Scheme.{0}) ∧
    ∃ _ : GeometricallyIntegral π,
      letI := GeometricallyIntegral.isIntegral_of_subsingleton π
      CanonicalRatios π

theorem AdjointCover.model {f : Binary} {g : RatFunc ℚ}
    (h : AdjointCover f g) : HasModel f g := by
  obtain ⟨S,B,T,j,u,c,v,w,π,hj,hc,hu,hw,hs,hp,hd,hg,h⟩ := h
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact model_of_pullback j u c v w hu hw π hp hd (general_type_of_ratios π hp h)

end
end MO21003
#print axioms MO21003.AdjointCover.model
