import Base
import Generate
import Interpret
import Parser

/-! This file stops at one semantic theorem. No admitted FC theorem is imported.
The recursive axioms are a padded version of the semantic theory. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1

namespace TarskiDC

def dcTheory : L.Theory := base ∪ scheme

theorem dc_model_iff (M : Type*) [L.Structure M] :
    M ⊨ dcTheory ↔ (Laws M ∧ M ⊨ incl.onTheory Theory.field) ∧ DC M := by
  rw [dcTheory, Theory.model_union_iff, base_iff, scheme_iff]

theorem dc_model_real : ℝ ⊨ dcTheory :=
  base_real.union ((scheme_iff ℝ).mpr dc_real)

theorem padded_iff (M : Type*) [L.Structure M] : M ⊨ theory base ↔ M ⊨ dcTheory := by
  rw [theory, dcTheory, Theory.model_union_iff, Theory.model_union_iff, padded_equiv present_scheme]

theorem recursive_base : (theory base).IsRecursive := recursive base_finite

theorem same_consequences (φ : L.Sentence) : theory base ⊨ᵇ φ ↔ dcTheory ⊨ᵇ φ := by
  constructor
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    have : M ⊨ theory base := (padded_iff M).mpr inferInstance
    exact h.realize_sentence M
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    have : M ⊨ dcTheory := (padded_iff M).mp inferInstance
    exact h.realize_sentence M

/-- These two effective one-sided searches have no Schanuel or completeness hypothesis. -/
theorem signed_search (b : Bool) :
    REPred fun n : ℕ => ∃ φ : L.Sentence, Encodable.encode φ = n ∧
      dcTheory ⊨ᵇ (if b then φ else φ.not) := by
  apply (OMA.solutionSearch _ recursive_base b).of_eq
  intro n
  simp only [same_consequences]

/-- This is precisely the semantic obligation used here from BG 14.4.
It makes no effectiveness claim. -/
def SemanticStep : Prop := RealSchanuelConjecture → dcTheory.IsComplete

theorem h2_of_semantic (h : SemanticStep) : H2 := by
  intro sc
  refine ⟨theory base, recursive_base, fun φ => ?_⟩
  have : ℝ ⊨ dcTheory := dc_model_real
  rw [same_consequences, Language.mem_completeTheory]
  exact ((h sc).realize_sentence_iff φ ℝ).symm

/-- Same conclusion as the FC question, with remaining hypotheses explicit. -/
theorem of_semantic (sc : RealSchanuelConjecture) (h : SemanticStep) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1.main
    OMA.solutionParser (h2_of_semantic h) OMA.solutionSearch sc

#print axioms TarskiDC.recursive_base
#print axioms TarskiDC.dc_model_iff
#print axioms TarskiDC.dc_model_real
#print axioms TarskiDC.signed_search
#print axioms TarskiDC.of_semantic
end TarskiDC
