import Passage

/-! The pairwise tests for the restricted operation, where the first
test uses real coefficients. No standard-part commutation at ±1 is assumed. -/
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

namespace TarskiDC

def RestrictedOut : Prop :=
  letI : L.Structure ℝ := restricted ℝ Real.exp
  ∀ (N : Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N → (N ⊨ rTheory) → ∀ f : ℝ →+* N, StrictMono f →
    (∀ x, f (E x) = E (f x)) → PolynomialBack E E f

def RestrictedReturn : Prop :=
  letI : L.Structure ℝ := restricted ℝ Real.exp
  TrueBack rTheory ℝ

theorem restricted_from (h : RestrictedOut) :
    letI : L.Structure ℝ := restricted ℝ Real.exp
    FromReal rTheory ℝ := by
  let : L.Structure ℝ := restricted ℝ Real.exp
  intro N n hn f
  obtain ⟨_,_,_,b,d⟩ := restricted_ordered N hn
  exact copies_of_polynomial (restricted_agrees ℝ Real.exp) b d (h N b hn) f

theorem restricted_above {K : Type} [L.Structure K] [Field K] [LinearOrder K]
    [IsOrderedRing K] (a : Agrees K) (he : ExpLaws (E : K → K)) (hd : DC K)
    (emb : ReductEmb K E) (out : RestrictedOut) (ret : RestrictedReturn) :
    ReductEq K E := by
  let e : K → K := E
  have hm := reduct_model a he hd
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  obtain ⟨f⟩ := emb
  exact above_equiv reduct_model_real (restricted_from out)
    (into_real reduct_model_real restricted_ordered ret) hm f

theorem of_restricted_passes (sc : RealSchanuelConjecture) (out : RestrictedOut)
    (ret : RestrictedReturn) (extendFull : FullExtension) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable := by
  apply of_semantic sc
  intro h
  have : ℝ ⊨ dcTheory := dc_model_real
  have heq (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) : M ≅[L] ℝ := by
    obtain ⟨N,_,_,_,_,hMN,a,he,hd,_,emb,_⟩ := embedded h M hm
    exact hMN.trans (extendFull N a he he.growth (restricted_above a he hd emb out ret))
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N => (heq M M.is_model).trans (heq N N.is_model).symm⟩

#print axioms of_restricted_passes
end TarskiDC
