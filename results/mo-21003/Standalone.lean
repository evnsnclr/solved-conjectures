import ClosedBL
import GenericCover
import Quadratic
import GeometricField

/-!
# Standalone consequences for every hypothetical pairing polynomial

The Bombieri–Lang input is proved. Neither of the geometric implications
below is proved in this file. There is no declaration named OMA.disproof.
-/

open MvPolynomial AlgebraicGeometry
namespace MO21003

/-- Three sufficient ways of constructing the surface in the high-genus case. -/
def CoverWitness (f : Binary) (g : RatFunc ℚ) : Prop :=
  HasModel f g ∨ AdjointCover f g ∨ FieldModel f g

/-- Every finite map of the generic curve to the line has degree ≥ 3. -/
def NoLowProjection (f : Binary) : Prop :=
  ∀ u : PlaneField, 0 < Module.finrank (projectionField f u) PlaneField →
    3 ≤ Module.finrank (projectionField f u) PlaneField

/-- Geometric integrality of the generic affine curve. -/
def GeometricFibre (f : Binary) : Prop :=
  GeometricallyIntegral
    (Spec.map (CommRingCat.ofHom (algebraMap (base f) (genericAffineRing f))))

/-- Unconditional obstruction, with no assumed instance of Bombieri–Lang. -/
theorem constraints {f : Binary} (hf : Function.Bijective (atPair f)) :
    (∀ c : ℚ, f ≠ C c) ∧ Primitive f ∧ GeometricFibre f ∧ NoLowProjection f ∧ ¬ AlternatePoint f ∧
      ∀ a b : ℚ, a ≠ b → ¬ CoverWitness f (cover a b 4) := by
  obtain ⟨hc,hp,hq,hm⟩ := necessary weakBombieriLangRat hf
  refine ⟨hc,hp,generic_affine_geometric hf.2,pencil_degree_ge_three hf.1,hq,?_⟩
  rintro a b hab (h|h|h)
  · exact hm a b hab h
  · exact hm a b hab h.model
  · exact no_field_model weakBombieriLangRat hf hab h

/-- Geometric existence problem on the generic fibre. In genus zero it
suffices to contradict NoLowProjection. In genus one a second point
over the plane field suffices. Only the last case needs a cover. -/
def RemainingGeometry : Prop :=
  ∀ f : Binary, (∀ c : ℚ, f ≠ C c) → Primitive f → GeometricFibre f → NoLowProjection f →
    ¬ AlternatePoint f → ∃ a b : ℚ, a ≠ b ∧ CoverWitness f (cover a b 4)

theorem disproof_of_geometry (h : RemainingGeometry) :
    ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f)) := by
  rintro ⟨f,hf⟩
  obtain ⟨hc,hp,hg,hd,hq,hm⟩ := constraints (f := f) hf
  obtain ⟨a,b,hab,h⟩ := h f hc hp hg hd hq
  exact hm a b hab h

theorem disproof_of_pencil_geometry (h : PencilGeometry) :
    ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f)) :=
  reduction weakBombieriLangRat h

end MO21003

#print axioms MO21003.constraints
#print axioms MO21003.disproof_of_geometry
