import Embedding
import FieldMaps

/-! The closed unit cube avoids escape to infinity. An arbitrary
exponential term, including nested exponentials, stays finite there.
Its standard part agrees exactly with evaluation over the reals. -/

noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open ArchimedeanClass
namespace TarskiDC

def BoxZero (K : Type) [L.Structure K] [Field K] [LinearOrder K]
    (d : ℕ) (t : OTerm) : Prop :=
  ∃ v : ℕ → K, (∀ i < d, -1 ≤ v i ∧ v i ≤ 1) ∧ t.eval K (fun _ => 0) v = 0

theorem real_agrees : Agrees ℝ :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩

section
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (a : Agrees K) (he : ExpLaws (E : K → K)) {d : ℕ}

include a he in
theorem finite_term (t : OTerm) (ht : t.isBounded d = true) (v : ℕ → K)
    (hv : ∀ i < d, 0 ≤ mk (v i)) :
    0 ≤ mk (t.eval K (fun _ => 0) v) ∧
    stdPart (t.eval K (fun _ => 0) v) = t.eval ℝ (fun _ => 0) (stdPart ∘ v) := by
  induction t with
  | fvar i => simp [OTerm.isBounded] at ht
  | bvar i => exact ⟨hv i (of_decide_eq_true ht),rfl⟩
  | zero =>
    change 0 ≤ mk (zeroR K) ∧ stdPart (zeroR K) = 0
    simp [a.zero]
  | one =>
    change 0 ≤ mk (oneR K) ∧ stdPart (oneR K) = 1
    simp [a.one]
  | neg t ih =>
    obtain ⟨h,e⟩ := ih ht
    simp only [OTerm.eval,a.neg,mk_neg,stdPart_neg,e]
    exact ⟨h,rfl⟩
  | exp t ih =>
    obtain ⟨h,e⟩ := ih ht
    exact ⟨he.finite h,(he.standard h).trans (congrArg Real.exp e)⟩
  | add t u ih jh =>
    obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨h,e⟩ := ih ht
    obtain ⟨k,f⟩ := jh hu
    change 0 ≤ mk (plus _ _) ∧ stdPart (plus _ _) = _
    rw [a.add, stdPart_add h k, e, f]
    exact ⟨(le_min h k).trans (min_le_mk_add _ _),rfl⟩
  | mul t u ih jh =>
    obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨h,e⟩ := ih ht
    obtain ⟨k,f⟩ := jh hu
    change 0 ≤ mk (times _ _) ∧ stdPart (times _ _) = _
    rw [a.mul, mk_mul, stdPart_mul h k, e, f]
    exact ⟨add_nonneg h k,rfl⟩

include a he in
theorem box_down (t : OTerm) (ht : t.isBounded d = true) :
    BoxZero K d t → BoxZero ℝ d t := by
  rintro ⟨v,hv,hz⟩
  have hlo : 0 ≤ mk (-1 : K) := by simp
  have hhi : 0 ≤ mk (1 : K) := by simp
  have hf (i) (hi : i < d) : 0 ≤ mk (v i) :=
    (le_min hlo hhi).trans (min_le_mk_of_le_of_le (hv i hi).1 (hv i hi).2)
  refine ⟨stdPart ∘ v,fun i hi => ?_,?_⟩
  · have hl := stdPart_monotoneOn hlo (hf i hi) (hv i hi).1
    have hr := stdPart_monotoneOn (hf i hi) hhi (hv i hi).2
    simpa using And.intro hl hr
  · rw [← (finite_term a he t ht v hf).2, hz, stdPart_zero]

include a in
theorem term_map (g : ℝ →+* K) (hg : ∀ r, g (Real.exp r) = E (g r))
    (v : ℕ → ℝ) (t : OTerm) :
    g (t.eval ℝ (fun _ => 0) v) = t.eval K (fun _ => 0) (g ∘ v) := by
  induction t with
  | fvar i => exact map_zero g
  | bvar i => rfl
  | zero => exact (map_zero g).trans a.zero.symm
  | one => exact (map_one g).trans a.one.symm
  | neg t ih =>
    exact (map_neg g _).trans ((congrArg Neg.neg ih).trans (a.neg _).symm)
  | exp t ih => exact (hg _).trans (congrArg E ih)
  | add t u ih jh =>
    exact (map_add g _ _).trans ((congrArg₂ (· + ·) ih jh).trans (a.add _ _).symm)
  | mul t u ih jh =>
    exact (map_mul g _ _).trans ((congrArg₂ (· * ·) ih jh).trans (a.mul _ _).symm)

include a in
theorem box_up (f : ℝ ↪[L] K) (t : OTerm) : BoxZero ℝ d t → BoxZero K d t := by
  obtain ⟨g,_,hs,hg⟩ := to_ring real_agrees a f
  rintro ⟨v,hv,hz⟩
  refine ⟨g ∘ v,fun i hi => ?_,?_⟩
  · simpa using And.intro (hs.monotone (hv i hi).1) (hs.monotone (hv i hi).2)
  · rw [← term_map a g hg v t, hz, map_zero]
end

/-- Any sentence presenting a closed box equation has the same truth
value in all models of the recursive theory. -/
theorem box_truth (sc : RealSchanuelConjecture) (d : ℕ) (t : OTerm) (ht : t.isBounded d = true)
    (φ : L.Sentence)
    (hφ : ∀ (K : Type) [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K],
      Agrees K → (K ⊨ φ ↔ BoxZero K d t))
    (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    M ⊨ φ ↔ ℝ ⊨ φ := by
  obtain ⟨N,s,g,o,r,he,a,hE,_,⟨f⟩,_⟩ := embedded sc M hm
  rw [he.realize_sentence φ, hφ N a, hφ ℝ real_agrees]
  exact ⟨box_down a hE t ht,box_up a f t⟩

#print axioms box_truth
end TarskiDC
