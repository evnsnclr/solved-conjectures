import GeneralWitnessDC
import Passage

/-!
Regular-root criteria for the two comparisons of Passage. These are
sufficient conditions. The first assumes finiteness of all regular roots
over the reals. The second assumes all regular roots over the lower model
are already in its image.
-/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift ArchimedeanClass
open TarskiExponentialFunctionProblem

def AllImplicit : Prop :=
  ∀ (M N : Type) [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] (f : M →+* N),
    Agrees N → DC N → ExpLaws (E : N → N) → ImplicitLaw f E

def RegularFinite : Prop :=
  ∀ (N : Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N → (N ⊨ dcTheory) → ∀ f : ℝ →+* N, StrictMono f →
    (∀ x, f (Real.exp x) = E (f x)) →
    ∀ (n : ℕ) (x : Fin n → N), Regular f E x → ∀ i, 0 ≤ mk (x i)

def RegularRange : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M → Agrees N → Above dcTheory ℝ M → (N ≅[L] ℝ) →
    ∀ f : M →+* N, StrictMono f → (∀ x, f (E x) = E (f x)) →
      ∀ (n : ℕ) (x : Fin n → N), Regular f E x → ∃ y, f ∘ y = x

theorem from_dc (G : AllImplicit) {M N : Type} [Field M] [Field N] [LinearOrder N]
    [IsOrderedRing N] [L.Structure N] (a : Agrees N) (hn : N ⊨ dcTheory) (f : M →+* N)
    {n : ℕ} (x : Fin n → N) :
    ∃ y, Regular f E y ∧ ∀ p, ev f E p x = 0 → ev f E p y = 0 := by
  let : TopologicalSpace N := Preorder.topology N
  let : OrderTopology N := ⟨rfl⟩
  have he := exp_laws a ((base_iff N).mp (Theory.model_union_iff.mp hn).1).1
  have hd := ((dc_model_iff N).mp hn).2
  exact regular_dc f a hd he (G M N f a hd he) x

theorem noEscape_of_regular (G : AllImplicit) (h : RegularFinite) : NoEscape := by
  intro N _ _ _ _ a hn f hf he n p hx
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hkeep⟩ := from_dc G a hn f x
  exact ⟨y,hkeep p hx,h N a hn f hf he n y hy⟩

theorem trueBack_of_regular (G : AllImplicit) (h : RegularRange) : TrueBack dcTheory ℝ := by
  intro M N _ _ _ _ _ _ _ _ a b hm hn f hf he n p hx
  obtain ⟨x,hx⟩ := hx
  have hn' : N ⊨ dcTheory := (Theory.model_iff _).mpr fun φ hφ =>
    (hn.realize_sentence φ).mpr ((Theory.model_iff _).mp dc_model_real φ hφ)
  obtain ⟨z,hz,hkeep⟩ := from_dc G b hn' f x
  obtain ⟨y,rfl⟩ := h M N a b hm hn f hf he n z hz
  have hg : graph E id (f ∘ y) = f ∘ graph E id y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (he (y i)).symm
  have hzero := hkeep p hx
  rw [ev,hg,← eval₂_comp] at hzero
  exact ⟨y,f.injective (hzero.trans (map_zero f).symm)⟩

theorem of_regular (sc : RealSchanuelConjecture) (G : AllImplicit)
    (hfin : RegularFinite) (hrange : RegularRange) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_two_pass sc (noEscape_of_regular G hfin) (trueBack_of_regular G hrange)

end TarskiDC.Reg

#print axioms TarskiDC.Reg.noEscape_of_regular
#print axioms TarskiDC.Reg.trueBack_of_regular
#print axioms TarskiDC.Reg.of_regular
