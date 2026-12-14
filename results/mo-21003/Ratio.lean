import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Field.Subfield.Basic

/-! A subfield containing a transcendence basis over ℚ has algebraic ambient field. -/
namespace MO21003

theorem algebraic_over_ratios {L : Type} [Field L] [Algebra ℚ L] (R : Subfield L)
    (x : Fin 2 → L) (hb : IsTranscendenceBasis ℚ x) (hx : ∀ i, x i ∈ R) :
    Algebra.IsAlgebraic R L := by
  let E : IntermediateField ℚ L := {
    R with
    algebraMap_mem' := fun r => by
      have h := SubfieldClass.ratCast_mem R r
      rwa [← map_ratCast (algebraMap ℚ L) r, Rat.cast_id] at h }
  have hs : IntermediateField.adjoin ℚ (Set.range x) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact hx i)
  let F := IntermediateField.adjoin ℚ (Set.range x)
  let : Algebra F E := (IntermediateField.inclusion hs).toAlgebra
  have : IsScalarTower F E L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F L := hb.isAlgebraic_field
  exact Algebra.IsAlgebraic.tower_top (K := F) E

end MO21003
