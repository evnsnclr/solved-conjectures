import Root

/-!
Countable-model reduction for the finite base plus parameterized definable completeness.
The carrier ℕ has arbitrary interpretations of every ordered exponential field symbol.
The usual arithmetic, exponential and order on ℕ play no role.
-/
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiDC TarskiExponentialFunctionProblem

namespace TarskiCountable

theorem infinite_of_laws {M : Type} [L.Structure M] (h : Laws M) : Infinite M := by
  have refl (x : M) : leR x x := (h x x x).1
  have strict (x y : M) : ltR x y → ltR (E x) (E y) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,_⟩ := h x y x
    exact hx
  have le (x y : M) (he : E x = E y) : leR x y := by
    by_contra hn
    have h' := strict y x hn
    apply h'
    rw [he]
    exact refl _
  have inj : Function.Injective (E : M → M) := fun x y he =>
    (h x y x).2.1 (le x y he) (le y x he.symm)
  refine ⟨fun hf => ?_⟩
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj (zeroR M)
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h x x x
  apply hp
  rw [hx]
  exact refl _

/-- Every countably infinite model with the concrete field axioms, order,
exponential laws, and parameterized completeness is elementarily equivalent to ℝ. -/
def NatCase : Prop :=
  ∀ (_ : L.Structure ℕ), Laws ℕ → ℕ ⊨ incl.onTheory Theory.field → DC ℕ → ℕ ≅[L] ℝ

open Cardinal in
theorem transfer (hn : NatCase) (M : Type) [L.Structure M]
    (hm : M ⊨ dcTheory) : M ≅[L] ℝ := by
  have : Infinite M := infinite_of_laws ((dc_model_iff M).mp hm).1.1
  have hsize : L.card ≤ ℵ₀ := by
    unfold Language.card
    exact mk_le_aleph0
  obtain ⟨N, ⟨e⟩, hN⟩ := L.exists_elementaryEmbedding_card_eq_of_le M (#ℕ)
    (by simp) (by simpa using hsize) (by simp)
  obtain ⟨f⟩ := Cardinal.eq.mp hN
  let : L.Structure ℕ := f.inducedStructure (L := L)
  let g : ℕ ↪ₑ[L] M := e.comp (f.inducedStructureEquiv (L := L)).symm.toElementaryEmbedding
  have ht := (g.theory_model_iff _).mpr hm
  obtain ⟨⟨hl,hf⟩,hd⟩ := (dc_model_iff ℕ).mp ht
  exact elementarilyEquivalent_iff.mpr fun φ =>
    (g.map_sentence φ).symm.trans ((hn _ hl hf hd).realize_sentence φ)

theorem countable_iff : NatCase ↔ dcTheory.IsComplete := by
  have : ℝ ⊨ dcTheory := dc_model_real
  constructor
  · intro hn
    refine Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
      ⟨Theory.Model.isSatisfiable ℝ, fun M N => ?_⟩
    exact (transfer hn M M.is_model).trans (transfer hn N N.is_model).symm
  · intro hc s hl hf hd
    have : ℕ ⊨ dcTheory := (dc_model_iff ℕ).mpr ⟨⟨hl,hf⟩,hd⟩
    exact hc.models_elementarily_equivalent ℕ ℝ

theorem nat_case_iff_step :
    (RealSchanuelConjecture → NatCase) ↔ SemanticStep :=
  forall_congr' fun _ => countable_iff

theorem of_nat_case (hs : RealSchanuelConjecture) (h : RealSchanuelConjecture → NatCase) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_semantic hs (nat_case_iff_step.mp h)

#print axioms nat_case_iff_step
#print axioms of_nat_case
end TarskiCountable
