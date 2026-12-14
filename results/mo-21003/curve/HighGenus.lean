import Residual

/-!
# Reduction of MO 21003 to three canonical forms in genus at least two

The genus is that of the generic function field, computed in any
separating chart. The geometric assertion HighGenusForms has no
arithmetic condition on the values of f at rational points.
-/

open FunctionField.Chart
namespace MO21003

/-- A hypothetical bijection must have generic genus at least two. -/
theorem high_genus_of_pairing {f : Binary} (h : Function.Bijective (atPair f))
    [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
    [IsScalarTower (base f) (Polynomial (base f)) K2]
    [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
    [FunctionField (base f) K2] [Algebra.IsSeparable (RatFunc (base f)) K2]
    [FunctionField.IsFullConstantField (base f) K2] :
    2 ≤ genus (base f) K2 := by
  obtain ⟨hf,_,_,hd,hq,_⟩ := constraints h
  rcases genus_restriction hd with ⟨hg,hn⟩ | hg
  · exact (hq (genus_one_alternate hf hg hn)).elim
  · exact hg

/-- The remaining geometric statement. Existence of the marked model,
extension from codimension one, and independence of the ratios are proved
separately. No low-genus hypothesis remains to be discharged. -/
def HighGenusForms : Prop :=
  ∀ (f : Binary) (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c), Primitive f → GeometricFibre f →
    ∀ [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
      [IsScalarTower (base f) (Polynomial (base f)) K2]
      [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
      [IsScalarTower (base f) (RatFunc (base f)) K2]
      [FunctionField (base f) K2] [Algebra.IsSeparable (RatFunc (base f)) K2]
      [FunctionField.IsFullConstantField (base f) K2],
      2 ≤ genus (base f) K2 → ∃ (a b : ℚ) (hab : a ≠ b), CoverForms hf hab

theorem curves_of_high (h : HighGenusForms) : CurveGeometry := by
  intro f hf hp hg p r t₁ t₂ t₃ hfin hsep hfull
  exact ⟨genus_one_alternate hf,h f hf hp hg⟩

end MO21003
#print axioms MO21003.high_genus_of_pairing
#print axioms MO21003.curves_of_high
