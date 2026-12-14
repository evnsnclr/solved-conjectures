/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/Vojta/Geometry/Lang/Induction.lean, lines 63–100.
See ../../lean/LICENSE-OpenAI-Lean for the original license.
Changes on 14 December 2026 specialize to ℚ, prove integrality and identify
the full function field via the inclusion of the generic point.
-/
import OAI.NumberTheory.Vojta.Geometry.Lang.Specialization
import OAI.NumberTheory.Vojta.Geometry.Marking.GenericInclusions
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Smooth projective models of finitely generated fields

Following OpenAI's private lemma `model` in Lang.Induction, start with a
finite type algebra with fraction field L and compactify a smooth affine
open containing its generic point. The dense monomorphism from Spec L
identifies the whole function field of the resulting variety.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
namespace MO21003

theorem smooth_model (L : Type) [Field L] [CharZero L]
    (h : (⊤ : IntermediateField ℚ L).FG) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ sp ℚ),
      Projective π ∧ Smooth π ∧ Nonempty (Y.Fn ≃+* L) := by
  have : Algebra.EssFiniteType ℚ L := IntermediateField.fg_top_iff.mp h
  obtain ⟨R, _, _⟩ := Geometry.Lang.finite_subalg ℚ L
  let p := Sp.map (algebraMap ℚ R)
  let a := Sp.map (algebraMap R L)
  have : LocallyOfFiniteType p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have : IsPreimmersion a := .of_isLocalization (nonZeroDivisors R)
  have : IsSchemeTheoreticallyDominant a :=
    dense_specMap _ (IsFractionRing.injective R L)
  obtain ⟨x, hx⟩ := a.denseRange.exists_mem_open p.smoothLocus.isOpen
    p.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨_, ⟨U : (Sp R).Opens, hU, rfl⟩, hxU, sub⟩ :=
    (Sp R).isBasis_affineOpens.exists_subset_of_mem_open hx p.smoothLocus.isOpen
  have : IsAffine U.toScheme := hU
  have hs : Smooth (U.ι ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq U.ι p]
    exact top_unique fun y _ => sub y.property
  let b := IsOpenImmersion.lift U.ι a (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x])
  have e : b ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  have : Mono b := mono_of_mono_fac e
  have : IsDominant (b ≫ U.ι) := by rw [e]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion b U.ι
  have := Resolution.assemblyStep
  obtain ⟨M, proj, -⟩ := Resolution.compactifyAffine _ hs
  have : IsDominant M.j := ⟨M.dense⟩
  let η := b ≫ M.j
  have := Smooth.isReduced M.π
  have := Geometry.irreducibleSpace_of_isDominant η
  have := isIntegral_of_irreducibleSpace_of_isReduced M.Y
  obtain ⟨i, -⟩ := Geometry.IsGenericInclusion.of_isDominant η
  let e' := (Scheme.ΓSpecIso M.Y.functionField).symm ≪≫
    Scheme.Γ.mapIso i.op ≪≫ Scheme.ΓSpecIso (CommRingCat.of L)
  refine ⟨M.Y, inferInstance, M.π, (Comparison.projective_iff _).mpr proj,
    inferInstance, ?_⟩
  exact ⟨e'.commRingCatIsoToRingEquiv⟩

end MO21003

#print axioms MO21003.smooth_model
