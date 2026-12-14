import Canonical
import GermPoint
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality

/-! Density of points on any model whose field embeds in a germ of ℚ.
One nonempty affine open outside the proposed exceptional set suffices. -/
open CategoryTheory AlgebraicGeometry Filter OAI.NumberTheory.Vojta
namespace MO21003

theorem dense_of_field_map {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ sp ℚ) (hp : Projective π)
    {ι : Type} (l : Filter ι) [l.NeBot] (φ : Y.Fn →+* Germ l ℚ) :
    Dense {z : Y | ∃ x : sp ℚ ⟶ Y, x ≫ π = 𝟙 _ ∧ z ∈ Set.range x} := by
  rw [dense_iff_closure_eq]
  let Z := closure {z : Y | ∃ x : sp ℚ ⟶ Y, x ≫ π = 𝟙 _ ∧ z ∈ Set.range x}
  have hZ : IsClosed Z := isClosed_closure
  by_contra he
  have hgen : genericPoint Y ∉ Z := by
    intro hx
    have hg := closure_minimal (Set.singleton_subset_iff.mpr hx) hZ
    rw [genericPoint_closure] at hg
    exact he (Set.eq_univ_of_univ_subset hg)
  let V : Y.Opens := ⟨Zᶜ,hZ.isOpen_compl⟩
  obtain ⟨U,hU,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ V from hgen)
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  have := (Comparison.projective_iff _).mp hp
  have := IsProjective.isProper π
  obtain ⟨c,hc⟩ := Spec.map_surjective (hU.fromSpec ≫ π)
  let := c.hom.toAlgebra
  have : Algebra.FiniteType ℚ Γ(Y,U) := by
    apply RingHom.finiteType_algebraMap.mp
    change c.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := c)).mp
    rw [hc]
    infer_instance
  obtain ⟨q⟩ := germ_point l (φ.comp (Y.germToFunctionField U).hom)
  let p : sp ℚ ⟶ Y := Spec.map (CommRingCat.ofHom q) ≫ hU.fromSpec
  have hm : p (supp (𝟙 (sp ℚ))) ∈ Z :=
    subset_closure ⟨p,rational_endomorphism _,⟨_,rfl⟩⟩
  apply (show p (supp (𝟙 (sp ℚ))) ∉ Z from ?_) hm
  apply hsub
  change p (supp (𝟙 (sp ℚ))) ∈ (U : Set Y)
  rw [← hU.range_fromSpec]
  exact ⟨_,rfl⟩

theorem forbids_field_map (bl : WeakBombieriLangRat) {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ sp ℚ) (hp : Projective π)
    (hd : 0 < topologicalKrullDim Y) (hgt : GeneralType π ∅)
    {ι : Type} (l : Filter ι) [l.NeBot] (φ : Y.Fn →+* Germ l ℚ) : False := by
  have h := dense_of_field_map π hp l φ
  have := Geometry.geom_integral_of_dense π h
  obtain ⟨Z,hZ,he,hp⟩ := bl π hp hd hgt
  apply he
  apply Set.eq_univ_of_univ_subset
  rw [← h.closure_eq]
  apply closure_minimal _ hZ
  rintro z ⟨x,hx,hz⟩
  exact hp x hx hz

end MO21003
#print axioms MO21003.forbids_field_map
