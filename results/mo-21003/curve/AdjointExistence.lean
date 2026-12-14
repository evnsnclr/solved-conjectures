import InfinityTest
import HighGenus

/-!
# From rational adjoints to the exact remaining geometry

The genus hypothesis holds in every separating chart of the pencil,
so it may be applied after choosing a projection suited to f.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Filter
open scoped TensorProduct
open FunctionField.Chart
namespace MO21003
noncomputable section
variable {f p : Binary} {a b : ℚ}

/-- The polynomial and valuation data to be constructed. -/
def RationalAdjoints (f : Binary) : Prop :=
  ∃ p q : Binary, p ≠ 0 ∧ p.totalDegree < f.totalDegree ∧ q.totalDegree < f.totalDegree ∧
    (∀ c : ℚ, q ≠ MvPolynomial.C c * p) ∧
    ∀ᶠ a in cofinite, AtInfinity f p a ∧ AtInfinity f q a

theorem scalar_of_pole_test (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    (hab : a ≠ b) (ha : AffineGood f a) (hb : AffineGood f b)
    (ha' : AtInfinity f p a) (hb' : AtInfinity f p b)
    {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ sp ℚ} (h : Geometry.SmoothN π 2) :
    letI := coverAlgebra hf hab
    ∀ e : Y.Fn ≃+* K2 ⊗[base f] RatFunc ℚ, ScalarRegular π e a p := by
  let := coverAlgebra hf hab
  intro e x hx u hu
  let z := planeCoordinates e
  have hz : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl
  have hh : polynomialValue e f ≠ π.spFn a := by
    rw [← polynomialValue_C π e a]
    exact (polynomialValue_injective e).ne (hf a)
  have hw (j : ℕ) := weighted_regular (j := j) h x (polynomialValue_injective e)
    (polynomialValue_eq π e) (polynomialValue_C π e) hab ha hb ha' hb'
    (on_cover_equation π e (coverAlgebra_parameter hf hab)) hh
  rw [← regular_genericVolume_iff h hu,← regular_genericVolume_iff h hu]
  have h1 := hw (j := 1) (by decide) (by decide)
  have h2 := hw (j := 2) (by decide) (by decide)
  change ![polynomialValue e (MvPolynomial.X 0),polynomialValue e (MvPolynomial.X 1)] =
    planeCoordinates e at hz
  rw [hz] at h1 h2
  unfold multiplier
  rw [map_sub, polynomialValue_C π]
  constructor
  · convert h1 using 1
    ring
  · convert h2 using 1
    ring

theorem RationalAdjoints.cover_forms (h : RationalAdjoints f)
    (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    ∃ a b : ℚ, ∃ hab : a ≠ b, CoverForms hf hab := by
  obtain ⟨p,q,hp,dp,dq,hq,hinf⟩ := h
  obtain ⟨r,hr,hs⟩ := exists_critical_polynomial f
  have hn : ∀ᶠ a in cofinite, r.eval a ≠ 0 :=
    (Polynomial.finite_setOfPred_isRoot hr).compl_mem_cofinite
  obtain ⟨a,ha,ha₁,ha₂⟩ := (hn.and hinf).exists
  obtain ⟨b,⟨hb,hb₁,hb₂⟩,hne⟩ := ((hn.and hinf).and (eventually_cofinite_ne a)).exists
  have hab := hne.symm
  refine ⟨a,b,hab,coverforms_of_scalar hf hab hp dp dq hq ?_⟩
  let := coverAlgebra hf hab
  intro Y hY π _ hπ hd e
  have hg := smoothN_of_dim (n := 2) π (by simpa using hd)
  exact ⟨scalar_of_pole_test hf hab (hs a ha) (hs b hb) ha₁ hb₁ hg e,
    scalar_of_pole_test hf hab (hs a ha) (hs b hb) ha₂ hb₂ hg e⟩

def AllChartsLarge (f : Binary) : Prop :=
  ∀ [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
    [IsScalarTower (base f) (Polynomial (base f)) K2]
    [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
    [IsScalarTower (base f) (RatFunc (base f)) K2]
    [FunctionField (base f) K2] [Algebra.IsSeparable (RatFunc (base f)) K2]
    [FunctionField.IsFullConstantField (base f) K2], 2 ≤ genus (base f) K2

/-- This is the remaining algebraic implication. -/
def AdjointExistence : Prop :=
  ∀ (f : Binary), (∀ c : ℚ, f ≠ MvPolynomial.C c) → Primitive f → GeometricFibre f →
    AllChartsLarge f → RationalAdjoints f

theorem geometry_of_adjoint_existence (h : AdjointExistence) : RemainingGeometry := by
  intro f hf hp hg hd hq
  have hlarge : AllChartsLarge f := by
    intro p r t₁ t₂ t₃ hfin hsep hfull
    rcases genus_restriction hd with ⟨h1,h2⟩ | h2
    · exact (hq (genus_one_alternate hf h1 h2)).elim
    · exact h2
  obtain ⟨a,b,hab,hforms⟩ := (h f hf hp hg hlarge).cover_forms hf
  exact ⟨a,b,hab,.inr (.inr (model_of_forms hforms hp))⟩

end
end MO21003
#print axioms MO21003.geometry_of_adjoint_existence
