import Standalone
import Poles
import GenusOne

/-!
# Geometric input after constructing the models

The theorem geometry_of_cases isolates the remaining geometric problem
without Bombieri–Lang or any Zariski density or arithmetic assumption.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace MO21003

/-- The canonical section requirement for the chosen branch parameters.
Models are supplied to the implication. Existence is proved in smooth_cover. -/
def CoverForms {f : Binary} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    {a b : ℚ} (hab : a ≠ b) : Prop :=
  letI := coverAlgebra hf hab
  ∀ (Y : Scheme.{0}) [IsIntegral Y] (π : Y ⟶ sp ℚ), Projective π →
    Smooth π → topologicalKrullDim Y = 2 →
    ∀ e : Y.Fn ≃+* K2 ⊗[base f] RatFunc ℚ, PoleCondition (f := f) π e

theorem model_of_forms {f : Binary} {hf : ∀ c : ℚ, f ≠ MvPolynomial.C c}
    {a b : ℚ} {hab : a ≠ b} (h : CoverForms hf hab) (hp : Primitive f) :
    FieldModel f (cover a b 4) := by
  let := coverAlgebra hf hab
  have := coverAlgebra_algebraic hf hab
  have ht := hp.cover_field hf hab
  obtain ⟨Y,hY,π,hπ,hs,hd,⟨e⟩⟩ := smooth_cover hf hp hab
  have hi := (adjoints_of_poles π (h Y π hπ hs hd e)).independent hp ht
  have hdeg : letI := π.spFn.toAlgebra; Algebra.trdeg ℚ Y.Fn = 2 := by
    let := π.spFn.toAlgebra
    let := ht.toField
    exact e.toRatAlgEquiv.trdeg_eq.trans (cover_trdeg ht)
  have hg := (surface_of_forms π hπ hdeg hi).2
  exact ⟨coverAlgebra hf hab,coverAlgebra_parameter hf hab,Y,hY,π,hπ,
    by rw [hd]; norm_num, hg,⟨e.toRingHom⟩⟩

/-- Sufficient geometric alternatives for an arbitrary primitive pencil.
This proposition is the outstanding theorem. -/
def PencilCases : Prop :=
  ∀ (f : Binary) (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c), Primitive f → GeometricFibre f →
    (∃ u : K2, Module.finrank (projectionField f u) K2 = 1 ∨
      Module.finrank (projectionField f u) K2 = 2) ∨
    HasGenusOneChart f ∨ ∃ (a b : ℚ) (hab : a ≠ b), CoverForms hf hab

theorem geometry_of_cases (cases : PencilCases) : RemainingGeometry := by
  intro f hf hp hg hn hq
  rcases cases f hf hp hg with ⟨u,hu⟩ | h | ⟨a,b,hab,h⟩
  · have h := hn u
    change 0 < Module.finrank (projectionField f u) K2 →
      3 ≤ Module.finrank (projectionField f u) K2 at h
    rcases hu with he | he <;> rw [he] at h <;> exact (absurd h (by decide))
  · exact (hq h.alternate_point).elim
  · exact ⟨a,b,hab,Or.inr (Or.inr (model_of_forms h hp))⟩

theorem disproof_of_cases (cases : PencilCases) :
    ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f)) :=
  disproof_of_geometry (geometry_of_cases cases)

end MO21003
#print axioms MO21003.geometry_of_cases
#print axioms MO21003.disproof_of_cases
