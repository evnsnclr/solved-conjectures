import Embedding
import Robinson
import RestrictedTheory
import Growth

/-! Two explicit remaining obligations. In the first, only finite diagrams
of restricted fields must reflect, with parameters fixed. The second is
the implication from restricted to full elementary equivalence. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

namespace TarskiDC

def ModelsOf (T : L.Theory) (M : Type) [L.Structure M] : Prop := M ⊨ T

theorem closed_models (T : L.Theory) : RClosed (ModelsOf T) := by
  intro M N s hm
  exact (Theory.model_iff _).mpr fun φ hφ =>
    (rup_sent M N φ).mpr ((Theory.model_iff _).mp hm φ hφ)

/-- The finite-diagram obligation in the Robinson test for BG 12.4.
The ambient structures have zero extension outside the open unit interval. -/
def RestrictedReflection : Prop := Reflects (ModelsOf rTheory)

/-- The direction of Ressayre's theorem needed here, with the growth
scheme and the full model assumptions made explicit. -/
def FullExtension : Prop :=
  ∀ (K : Type) [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K],
    Agrees K → ExpLaws (E : K → K) → Growth (E : K → K) → ReductEq K E → K ≅[L] ℝ

theorem restricted_equiv (hr : RestrictedReflection) {K : Type} [L.Structure K]
    [Field K] [LinearOrder K] [IsOrderedRing K] (a : Agrees K)
    (he : ExpLaws (E : K → K)) (hd : DC K) (emb : ReductEmb K E) :
    ReductEq K E := by
  let e : K → K := E
  have hk := reduct_model a he hd
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  obtain ⟨f⟩ := emb
  exact (Reflects.equiv hr (closed_models rTheory) reduct_model_real hk f).symm

theorem equiv_of_transfer (hr : RestrictedReflection) (hf : FullExtension)
    (sc : RealSchanuelConjecture) (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    M ≅[L] ℝ := by
  obtain ⟨N,_,_,_,_,hMN,a,he,hd,_,emb,_⟩ := embedded sc M hm
  exact hMN.trans (hf N a he he.growth (restricted_equiv hr a he hd emb))

theorem semantic_of_transfer (hr : RestrictedReflection) (hf : FullExtension) :
    SemanticStep := by
  intro sc
  have : ℝ ⊨ dcTheory := dc_model_real
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N =>
      (equiv_of_transfer hr hf sc M M.is_model).trans (equiv_of_transfer hr hf sc N N.is_model).symm⟩

theorem of_transfer (sc : RealSchanuelConjecture) (hr : RestrictedReflection)
    (hf : FullExtension) : (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_semantic sc (semantic_of_transfer hr hf)

/-- Trade both transfer hypotheses for direct reflection in the full
language. This alternate argument is a sufficient condition only. -/
theorem of_full_reflection (sc : RealSchanuelConjecture) (hr : Reflects (ModelsOf dcTheory)) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable := by
  apply of_semantic sc
  intro h
  have hreal : ℝ ⊨ dcTheory := dc_model_real
  have heq (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) : M ≅[L] ℝ := by
    obtain ⟨N,_,_,_,_,hMN,_,_,_,⟨f⟩,_⟩ := embedded h M hm
    have hn : N ⊨ dcTheory := (Theory.model_iff _).mpr fun φ hφ =>
      (hMN.realize_sentence φ).mp ((Theory.model_iff _).mp hm φ hφ)
    exact hMN.trans (hr.equiv (closed_models dcTheory) hreal hn f).symm
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N => (heq M M.is_model).trans (heq N N.is_model).symm⟩

#print axioms of_transfer
#print axioms of_full_reflection
end TarskiDC
