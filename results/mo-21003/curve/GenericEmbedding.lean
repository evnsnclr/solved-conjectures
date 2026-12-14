import PencilTransfer
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Embedding the generic pencil in a valued extension

The residue of the pencil parameter is transcendental over F. This embeds
the coefficient field F(u) trivially valued in L. Any x of value greater
than one is then transcendental over this copy of the coefficient field.
-/

open Polynomial
open scoped RatFunc

noncomputable section
namespace MO21003

variable {F k L Γ : Type*} [Field F] [Field k] [Field L]
    [Algebra F k] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ)

theorem GenericResidue.embedding {u : k} (hu : Transcendental F u)
    (hgen : IntermediateField.adjoin F {u} = ⊤)
    {z : L} (hz : GenericResidue v F z) :
    ∃ ψ : k →ₐ[F] L, ψ u = z ∧ ∀ c : k, c ≠ 0 → v (ψ c) = 1 := by
  have ht : Transcendental F z := by
    rintro ⟨p,hp,hz'⟩
    have he := hz p hp
    rw [hz', map_zero] at he
    exact zero_ne_one he
  let e := (IntermediateField.inclusion hgen.ge).comp
    IntermediateField.topEquiv.symm.toAlgHom
  let f := (RatFunc.algEquivOfTranscendental u hu).symm.toAlgHom.comp e
  let g := (IntermediateField.adjoin F {z}).val.comp
    (RatFunc.algEquivOfTranscendental z ht).toAlgHom
  refine ⟨g.comp f, ?_, ?_⟩
  · have hf : f u = RatFunc.X := RatFunc.algEquivOfTranscendental_symm_gen u hu
    rw [AlgHom.comp_apply, hf]
    exact RatFunc.algEquivOfTranscendental_X z ht
  · intro c hc
    have hf : f c ≠ 0 := fun h => hc (f.injective (h.trans (map_zero f).symm))
    change v (((RatFunc.algEquivOfTranscendental z ht (f c)) : L)) = 1
    rw [RatFunc.algEquivOfTranscendental_apply, v.map_div,
      hz _ (RatFunc.num_ne_zero hf), hz _ (RatFunc.denom_ne_zero _), div_one]

/-- The parameter and chart variable specialize simultaneously. -/
theorem generic_embedding {u : k} (hu : Transcendental F u)
    (hgen : IntermediateField.adjoin F {u} = ⊤)
    {z x : L} (hz : GenericResidue v F z) (hx : 1 < v x) :
    ∃ φ : RatFunc k →+* L, φ RatFunc.X = x ∧ φ (RatFunc.C u) = z ∧
      ∀ c : k, c ≠ 0 → v (φ (RatFunc.C c)) = 1 := by
  obtain ⟨ψ,hψ,htr⟩ := hz.embedding v hu hgen
  let _ := ψ.toRingHom.toAlgebra
  have : v.IsTrivialOn k := ⟨htr⟩
  have ht : Transcendental k x := by
    rintro ⟨p,hp,hx'⟩
    have he := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx hp
    rw [hx', map_zero] at he
    exact (pow_ne_zero _ (zero_lt_one.trans hx).ne') he.symm
  let φ := (IntermediateField.adjoin k {x}).val.comp
    (RatFunc.algEquivOfTranscendental x ht).toAlgHom
  have hφ (c : k) : φ (RatFunc.C c) = ψ c := φ.commutes c
  refine ⟨φ.toRingHom, RatFunc.algEquivOfTranscendental_X x ht, (hφ u).trans hψ, ?_⟩
  intro c hc
  exact (congrArg v (hφ c)).trans (htr c hc)

end MO21003

#print axioms MO21003.generic_embedding
