import OAI.NumberTheory.Vojta.Statements
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.KrullDimension

/-!
# Weak Bombieri–Lang in the OpenAI scheme language

For a positive-dimensional projective variety of general type, adjoin the
finitely many remaining rational points to the exceptional closed subset.
Every rational point is a section of the structure map. Its image is closed
and omits the generic point.

The inputs correspond to `geometric_and_arithmetic_setup` and
`strong_bombieri_lang` from `OAI.NumberTheory.Vojta.Main` at openai/math
0a7d702ba75db81ba09de7600adeefcd637588c1. This file only imports the
definitions of those inputs.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta

namespace MO21003

/-- Non-density over the ground field, with the same general-type and
projectivity predicates as the OpenAI theorems. -/
def WeakBombieriLang (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π],
    Projective π → 0 < topologicalKrullDim X → GeneralType π ∅ →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ x : sp K ⟶ X, x ≫ π = 𝟙 (sp K) → Set.range x ⊆ Z

abbrev WeakBombieriLangRat : Prop := WeakBombieriLang ℚ

private theorem proper_closed_omits_generic {X : Scheme.{0}} [IsIntegral X]
    {Z : Set X} (hc : IsClosed Z) (hp : Z ≠ Set.univ) :
    genericPoint X ∉ Z := by
  intro h
  have hs := closure_minimal (Set.singleton_subset_iff.mpr h) hc
  rw [genericPoint_closure] at hs
  exact hp (Set.eq_univ_of_univ_subset hs)

private theorem section_range_closed_proper {K : Type} [Field K]
    {X : Scheme.{0}} (π : X ⟶ sp K) (hd : 0 < topologicalKrullDim X)
    (x : sp K ⟶ X) (hx : x ≫ π = 𝟙 (sp K)) :
    IsClosed (Set.range x) ∧ Set.range x ≠ Set.univ := by
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id π x hx
  refine ⟨x.isClosedEmbedding.isClosed_range, fun he => ?_⟩
  have : Subsingleton X := (Set.range_eq_univ.mp he).subsingleton
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology X)

theorem weakBombieriLang_of_strong (setup : Setup) (strong : StrongBombieriLang)
    {K : Type} [Field K] [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG) :
    WeakBombieriLang K := by
  intro X π hgi hp hd hG
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have hne : (∅ : Set X) ≠ Set.univ := Set.empty_ne_univ
  have geo := (setup.projective π hp).geometric ∅ isClosed_empty hne
  have hpai := geo.pair_iff.mpr hG
  have he := geo.pair hpai
  let S := {x : sp K ⟶ X | x ≫ π = 𝟙 (sp K) ∧ Set.range x ⊆ (E π ∅)ᶜ}
  have hfin : S.Finite := by
    have h := (strong hK π hp ∅ isClosed_empty hne hpai (IntermediateField.fg_top K K)).1 rfl
    have hself : spMap (algebraMap K K) = 𝟙 (sp K) := Spec.map_id _
    rw [hself] at h
    exact h
  refine ⟨E π ∅ ∪ ⋃ x ∈ S, Set.range x, he.closed.union
    (hfin.isClosed_biUnion fun x hx => (section_range_closed_proper π hd x hx.1).1), ?_, ?_⟩
  · intro hu
    have hm : genericPoint X ∈ E π ∅ ∪ ⋃ x ∈ S, Set.range x := hu.symm ▸ Set.mem_univ _
    rcases hm with hm | hm
    · exact proper_closed_omits_generic he.closed he.ne_univ hm
    · obtain ⟨x, hx, hxg⟩ := Set.mem_iUnion₂.mp hm
      have hr := section_range_closed_proper π hd x hx.1
      exact proper_closed_omits_generic hr.1 hr.2 hxg
  · rintro x hx _ ⟨t, rfl⟩
    by_cases ht : x t ∈ E π ∅
    · exact Or.inl ht
    · have hsub : Set.range x ⊆ (E π ∅)ᶜ := by
        rintro _ ⟨u, rfl⟩
        rw [Subsingleton.elim u t]
        exact ht
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, ⟨hx, hsub⟩, t, rfl⟩)

theorem weakBombieriLangRat_of_strong (setup : Setup) (strong : StrongBombieriLang) :
    WeakBombieriLangRat :=
  weakBombieriLang_of_strong setup strong (IntermediateField.fg_top ℚ ℚ)

end MO21003

#print axioms MO21003.weakBombieriLangRat_of_strong
