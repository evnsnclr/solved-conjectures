import Finite
import RegularWitness
import RestrictedDC

/-! From real Schanuel to an embedding of the full real exponential
field in a model elementarily equivalent to the one given. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
namespace TarskiDC

theorem density : RegularDensity :=
  @exists_regular_near

theorem full_embedding {K : Type} [L.Structure K] [Field K] [LinearOrder K]
    (a : Agrees K) {f : ℝ → K} (h : Partial K E Set.univ f) :
    Nonempty (ℝ ↪[L] K) := by
  obtain ⟨h0,h1,ha,hn,hm,ho,he⟩ := h
  have hinj : Function.Injective f := fun x y hxy =>
    le_antisymm ((ho x trivial y trivial).mpr hxy.le) ((ho y trivial x trivial).mpr hxy.ge)
  have p0 (v : Fin 0 → ℝ) : (f ∘ v) = (Fin.elim0 : Fin 0 → K) := Subsingleton.elim _ _
  have p1 (v : Fin 1 → ℝ) : (f ∘ v) = ![f (v 0)] := by funext i; fin_cases i; rfl
  have p2 (v : Fin 2 → ℝ) : (f ∘ v) = ![f (v 0),f (v 1)] := by funext i; fin_cases i <;> rfl
  refine ⟨{ toFun := f, inj' := hinj, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro n b x
    rcases b with b | (b | b)
    · cases b
      · rw [p2]
        exact (ha (x 0) trivial (x 1) trivial _ trivial rfl).trans (a.add _ _).symm
      · rw [p2]
        exact (hm (x 0) trivial (x 1) trivial _ trivial rfl).trans (a.mul _ _).symm
      · rw [p1]
        exact (hn (x 0) trivial _ trivial rfl).trans (a.neg _).symm
      · rw [p0]
        exact (h0 _ trivial rfl).trans a.zero.symm
      · rw [p0]
        exact (h1 _ trivial rfl).trans a.one.symm
    · cases b
      rw [p1]
      exact he (x 0) trivial _ trivial rfl
    · exact Empty.elim b
  · intro n b x
    rcases b with b | (b | b)
    · exact Empty.elim b
    · exact Empty.elim b
    · cases b
      rw [p2]
      exact (a.le _ _).trans (ho (x 0) trivial (x 1) trivial).symm

def ContainsReal (N : Type) [L.Structure N] : Prop :=
  Nonempty (ℝ ↪[L] N)

theorem embedded (sc : RealSchanuelConjecture) (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Field N) (_ : LinearOrder N) (_ : IsOrderedRing N),
      (M ≅[L] N) ∧ Agrees N ∧ ExpLaws (E : N → N) ∧ DC N ∧ ContainsReal N ∧
      ReductEmb N E ∧ @DC N (restricted N E) := by
  have hu : Up M ⊨ dcTheory := Theory.model_iff _ |>.mpr fun φ hφ =>
    (up_sent M φ).mpr ((Theory.model_iff _).mp hm φ hφ)
  obtain ⟨_,_,_,a,_⟩ := field_exists (Theory.model_union_iff.mp hm).1
  obtain ⟨_,_,_,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have hp := finite_part b hE ((dc_model_iff _).mp hu).2 (up_full a b) sc density
  obtain ⟨N,s,g,o,r,c,hF,hD,hMN,f,hf⟩ := diagram b hu hp
  have heq : M ≅[L] Up M := elementarilyEquivalent_iff.mpr fun φ => (up_sent M φ).symm
  exact ⟨N,s,g,o,r,heq.trans hMN,c,hF,hD,full_embedding c hf,restrict_total hf,restricted_dc c hD⟩

/-- Positive existential search is complete for real truth. No model
completeness or restricted-to-full transfer is used for this fragment. -/
theorem existential_iff (sc : RealSchanuelConjecture) (φ : L.Sentence)
    (hex : BoundedFormula.IsExistential φ) :
    dcTheory ⊨ᵇ φ ↔ ℝ ⊨ φ := by
  have : ℝ ⊨ dcTheory := dc_model_real
  refine ⟨fun h => h.realize_sentence ℝ, fun h => Theory.models_sentence_iff.mpr ?_⟩
  intro M
  obtain ⟨N,s,g,o,r,he,_,_,_,⟨f⟩,_⟩ := embedded sc M M.is_model
  apply (he.realize_sentence φ).mpr
  unfold Sentence.Realize Formula.Realize at h ⊢
  have ht := hex.realize_embedding f h
  convert ht using 1

/-- The RE predicate may do arbitrary things off the existential fragment. -/
theorem existential_search (sc : RealSchanuelConjecture) :
    ∃ P : ℕ → Prop, REPred P ∧ ∀ φ : L.Sentence, BoundedFormula.IsExistential φ →
      (P (Encodable.encode φ) ↔ ℝ ⊨ φ) := by
  refine ⟨_,signed_search true,?_⟩
  intro φ h
  simp only [if_true, Encodable.encode_injective.eq_iff, exists_eq_left, existential_iff sc φ h]

#print axioms embedded
#print axioms existential_search
end TarskiDC
