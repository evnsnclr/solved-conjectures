import Surface
import CoverField

/-! # Two independent ratios on the base change

The base parameter is transcendental. A plane function outside ℚ(f)
remains transcendental over the new parameter field, since the parameter
field is algebraic over ℚ(f).
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace MO21003
noncomputable section

attribute [local instance 1500] RatFunc.instAlgebraOfPolynomial

private theorem independent_pair {L : Type} [Field L] [Algebra ℚ L]
    (ψ : RatFunc ℚ →+* L) (r : L)
    (hr : letI := ψ.toAlgebra; Transcendental (RatFunc ℚ) r) :
    AlgebraicIndependent ℚ ![ψ RatFunc.X, r] := by
  let := ψ.toAlgebra
  have ht : Transcendental ℚ (ψ RatFunc.X) :=
    (isAlgebraic_algHom_iff ψ.toRatAlgHom ψ.injective).not.mpr RatFunc.transcendental_X
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image 1).mpr
  have : Subsingleton {k : Fin 2 // k ≠ 1} := ⟨fun a b => Subtype.ext (by omega)⟩
  refine ⟨(algebraicIndependent_singleton_iff (⟨0,by decide⟩ : {k : Fin 2 // k ≠ 1})).mpr ht, ?_⟩
  have he : ({1}ᶜ : Set (Fin 2)) = {0} := by
    ext i
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    omega
  rw [he, Set.image_singleton]
  change Transcendental (Algebra.adjoin ℚ {ψ RatFunc.X}) r
  let e := ψ.toRatAlgHom
  have hh : Algebra.adjoin ℚ {ψ RatFunc.X} ≤ e.range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)
  apply Transcendental.of_tower_top_of_subalgebra_le hh
  let i := AlgEquiv.ofInjective e ψ.injective
  intro halg
  apply hr
  apply halg.ringHom_of_comp_eq i.symm (RingHom.id L) i.symm.injective
  ext x
  exact congrArg Subtype.val (i.apply_symm_apply x)

variable {f : Binary} [Algebra (base f) (RatFunc ℚ)]
local notation "T" => K2 ⊗[base f] RatFunc ℚ

def ratioPair (r : K2) : Fin 2 → T :=
  ![Algebra.TensorProduct.includeRight RatFunc.X, algebraMap K2 T r]

theorem independent_on_cover (h : Primitive f) [Algebra.IsAlgebraic (base f) (RatFunc ℚ)]
    (ht : IsField T) {r : K2} (hr : r ∉ base f) : AlgebraicIndependent ℚ (ratioPair (f := f) r) := by
  let := ht.toField
  have := ht.nontrivial
  let φ : K2 →ₐ[base f] T := Algebra.TensorProduct.includeLeft
  let ψ : RatFunc ℚ →ₐ[base f] T := Algebra.TensorProduct.includeRight
  have htr : Transcendental (base f) (φ r) :=
    (isAlgebraic_algHom_iff φ φ.injective).not.mpr (fun he => hr (h r he))
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower (base f) (RatFunc ℚ) T :=
    IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  apply independent_pair ψ.toRingHom (φ r)
  exact (Algebra.IsAlgebraic.transcendental_iff (base f) (RatFunc ℚ)).mp htr

end
end MO21003
#print axioms MO21003.independent_on_cover
