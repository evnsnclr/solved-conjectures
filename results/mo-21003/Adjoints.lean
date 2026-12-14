import FibreRatios
import SmoothModel

/-!
# Smooth projective surfaces for the base-changed pencil

For any nonconstant primitive polynomial and distinct a,b construct the
smooth projective surface, including its function field identification
and dimension. The existence of three regular forms is a separate assertion.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace MO21003
noncomputable section

variable {f : Binary} {a b : ℚ}

section
variable [Algebra (base f) (RatFunc ℚ)]
local notation "T" => K2 ⊗[base f] RatFunc ℚ

/-- A common nonzero regular canonical form whose products by t and by
some plane function outside the pencil field are also regular. -/
def Adjoints {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) : Prop :=
  let L := Geometry.canonical π
  ∃ (r : K2) (s : Y.Raw), r ∉ base f ∧ L.Reg s ∧ Y.atGen s ≠ 0 ∧
    ∀ i : Fin 2, ∃ w : Y.Raw, L.Reg w ∧
      Y.atGen w = e.symm (ratioPair (f := f) r i) * Y.atGen s

theorem Adjoints.independent {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ sp ℚ}
    {e : Y.Fn ≃+* T} [Algebra.IsAlgebraic (base f) (RatFunc ℚ)]
    (h : Adjoints (f := f) π e) (hp : Primitive f) (ht : IsField T) :
    IndependentForms π := by
  let := π.spFn.toAlgebra
  obtain ⟨r,s,hr,hs,h0,hw⟩ := h
  choose w h1 h2 using hw
  refine ⟨s,w,e.symm ∘ ratioPair (f := f) r,hs,h0,h1,h2,?_⟩
  exact (independent_on_cover hp ht hr).map
    (f := e.symm.toRatAlgEquiv.toAlgHom) e.symm.injective.injOn

theorem cover_dimension {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp ℚ)
    (hp : Projective π) (e : Y.Fn ≃+* T) [Algebra.IsAlgebraic (base f) (RatFunc ℚ)]
    (ht : IsField T) : topologicalKrullDim Y = 2 := by
  let := π.spFn.toAlgebra
  let := ht.toField
  have := (Comparison.projective_iff _).mp hp
  have := IsProjective.isProper π
  have hx : (Geometry.Volume.dim Y : Cardinal) = 2 :=
    (functionField_dimension π).symm.trans (e.toRatAlgEquiv.trdeg_eq.trans (cover_trdeg ht))
  have he : Geometry.Volume.dim Y = 2 := by exact_mod_cast hx
  rw [← Geometry.Volume.coe_dim π, he]
  norm_num

end

private theorem smooth_model_rat (L : Type) [Field L] [CharZero L] [A : Algebra ℚ L]
    (h : (⊤ : IntermediateField ℚ L).FG) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ sp ℚ),
      Projective π ∧ Smooth π ∧ Nonempty (Y.Fn ≃+* L) := by
  have he : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst A
  exact smooth_model L h

theorem smooth_cover (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) (hp : Primitive f)
    (hab : a ≠ b) :
    letI := coverAlgebra hf hab
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ sp ℚ),
      Projective π ∧ Smooth π ∧ topologicalKrullDim Y = 2 ∧
      Nonempty (Y.Fn ≃+* K2 ⊗[base f] RatFunc ℚ) := by
  let := coverAlgebra hf hab
  have := coverAlgebra_algebraic hf hab
  have ht := hp.cover_field hf hab
  let AQ : Algebra ℚ (K2 ⊗[base f] RatFunc ℚ) := inferInstance
  have := ht.nontrivial
  let := ht.toField
  have : CharZero (K2 ⊗[base f] RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap K2 _).injective
  obtain ⟨Y,hy,π,hπ,hs,⟨e⟩⟩ := smooth_model_rat (A := AQ) (K2 ⊗[base f] RatFunc ℚ) (hp.cover_fg hf hab)
  exact ⟨Y,hy,π,hπ,hs,cover_dimension π hπ e ht,⟨e⟩⟩

end
end MO21003
#print axioms MO21003.smooth_cover
#print axioms MO21003.Adjoints.independent
