import Chart
import RRSmall
import Trichotomy

/-!
# Residual geometric questions for a plane pencil

Genus here is Guanghao Li's adelic function-field genus for a separating
chart. We construct such a chart, so there is no need to identify genera
across different charts to obtain the reduction. Both geometric assertions
in CurveGeometry remain to be proved.
-/

open FunctionField.Chart
namespace MO21003

section
variable {f : Binary} [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
    [IsScalarTower (base f) (Polynomial (base f)) K2]
    [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
    [FunctionField (base f) K2] [Algebra.IsSeparable (RatFunc (base f)) K2]
    [FunctionField.IsFullConstantField (base f) K2]

/-- A hypothetical bijection has positive genus, and in genus one
it lacks even a noneffective divisor of degree two. -/
theorem genus_restriction (h : NoLowProjection f) :
    (genus (base f) K2 = 1 ∧ ∀ D : DivisorA (base f) K2, deg (base f) K2 D ≠ 2) ∨
    2 ≤ genus (base f) K2 := by
  have hn : ¬(genus (base f) K2 = 0 ∨ genus (base f) K2 = 1 ∧
      ∃ D : DivisorA (base f) K2, deg (base f) K2 D = 2) := by
    intro hs
    obtain ⟨u,hu⟩ := rr_small_projection (base f) K2 hs
    have h' := h u
    change 0 < Module.finrank (IntermediateField.adjoin (base f) {u}) K2 →
        3 ≤ Module.finrank (IntermediateField.adjoin (base f) {u}) K2 at h'
    omega
  by_cases hg : 2 ≤ genus (base f) K2
  · exact Or.inr hg
  have he : genus (base f) K2 = 1 := by omega
  exact Or.inl ⟨he,fun D hd => hn (.inr ⟨he,D,hd⟩)⟩
end

/-- Remaining tasks. In genus one it suffices to produce a second point
over the plane field. In higher genus it suffices to control three forms on
a suitable fourth-power cover. The only charts in scope are separating. -/
def CurveGeometry : Prop :=
  ∀ (f : Binary) (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c), Primitive f → GeometricFibre f →
    ∀ [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
      [IsScalarTower (base f) (Polynomial (base f)) K2]
      [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
      [IsScalarTower (base f) (RatFunc (base f)) K2]
      [FunctionField (base f) K2] [Algebra.IsSeparable (RatFunc (base f)) K2]
      [FunctionField.IsFullConstantField (base f) K2],
      (genus (base f) K2 = 1 →
        (∀ D : DivisorA (base f) K2, deg (base f) K2 D ≠ 2) → AlternatePoint f) ∧
      (2 ≤ genus (base f) K2 → ∃ (a b : ℚ) (hab : a ≠ b), CoverForms hf hab)

theorem geometry_of_curves (h : CurveGeometry) : RemainingGeometry := by
  intro f hf hp hg hd hq
  obtain ⟨p,r,h₁,h₂,h₃,hfin,hsep⟩ := pencil_separating_chart hf
  have : FunctionField.IsFullConstantField (base f) K2 := ⟨hp.algebraic_mem⟩
  obtain ⟨low,high⟩ := h f hf hp hg
  rcases genus_restriction hd with ⟨h1,h2⟩ | h2
  · exact (hq (low h1 h2)).elim
  · obtain ⟨a,b,hab,hforms⟩ := high h2
    exact ⟨a,b,hab,.inr (.inr (model_of_forms hforms hp))⟩

end MO21003
#print axioms MO21003.genus_restriction
#print axioms MO21003.geometry_of_curves
