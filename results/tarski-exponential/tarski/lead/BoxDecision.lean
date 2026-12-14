import BoxTransfer
import BoxSyntax

/-! Post's theorem gives a total computable Boolean procedure here.
All dimensions and all finite term trees share the same procedure.
The only promise on a meaningful input is syntactic well-formedness. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC

def Answer (b : Bool) (n : ℕ) : Prop :=
  ∃ φ : L.Sentence, Encodable.encode φ = n ∧ dcTheory ⊨ᵇ (if b then φ else φ.not)

theorem answer_box (sc : RealSchanuelConjecture) (b : Bool)
    (d : ℕ) (t : OTerm) (ht : t.isBounded d = true) :
    Answer b (Encodable.encode (boxSentence d t ht)) ↔
      (if b then BoxZero ℝ d t else ¬ BoxZero ℝ d t) := by
  have e := box_truth sc d t ht (boxSentence d t ht)
    (fun _ _ _ _ _ a => box_realize a d t ht)
  have r : ℝ ⊨ boxSentence d t ht ↔ BoxZero ℝ d t := box_realize real_agrees d t ht
  have hreal : ℝ ⊨ dcTheory := dc_model_real
  simp only [Answer, Encodable.encode_injective.eq_iff, exists_eq_left]
  constructor
  · intro h
    have h' := h.realize_sentence ℝ
    cases b <;> simpa only [Bool.false_eq_true, if_false, if_true, Sentence.realize_not, r] using h'
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    cases b <;>
      simpa only [Bool.false_eq_true, if_false, if_true, Sentence.realize_not,
        e M M.is_model,r] using h

theorem box_computable (sc : RealSchanuelConjecture) :
    ComputablePred fun n => Answer true (boxCode n) := by
  have hr (b : Bool) : REPred fun n => Answer b (boxCode n) :=
    Partrec.comp (signed_search b) boxCode_prim.to_comp
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨hr true,(hr false).of_eq ?_⟩
  intro n
  obtain ⟨d,t,ht,h⟩ := boxCode_total n
  rw [h,answer_box sc,answer_box sc]
  rfl

/-- Solvability on a closed unit cube for arbitrary terms in the
original language. The input is the pair of arity and OMA term code. -/
theorem box_decision (sc : RealSchanuelConjecture) :
    ∃ f : ℕ → Bool, Computable f ∧
      ∀ (d : ℕ) (t : OTerm), t.isBounded d = true →
        (f (Nat.pair d (encT t)) = true ↔
         ∃ v : ℕ → ℝ, (∀ i < d, -1 ≤ v i ∧ v i ≤ 1) ∧ t.eval ℝ (fun _ => 0) v = 0) := by
  obtain ⟨f,hf,heq⟩ := ComputablePred.computable_iff.mp (box_computable sc)
  refine ⟨f,hf,fun d t ht => ?_⟩
  have he := congrFun heq (Nat.pair d (encT t))
  change Answer true (boxCode (Nat.pair d (encT t))) = (f (Nat.pair d (encT t)) = true) at he
  rw [← he,boxCode_correct d t ht,answer_box sc]
  rfl

#print axioms box_decision
end TarskiDC
