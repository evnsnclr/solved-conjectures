import Fields
import RegularReal

/-! Terms and definable predicates with parameters for the FC language. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift

namespace TarskiDC
namespace Defs

variable {K : Type} [L.Structure K] {α β : Type} {n l : ℕ}

abbrev Td (f : (α → K) → K) := (Set.univ : Set K).TermDefinable L f
abbrev D (p : (α → K) → Prop) := (Set.univ : Set K).Definable L {x | p x}

theorem const (c : K) : Td fun _ : α → K => c :=
  ⟨(L.con (⟨c,Set.mem_univ c⟩ : (Set.univ : Set K))).term,
    rfl⟩

theorem var (i : α) : Td fun v : α → K => v i := ⟨.var i,rfl⟩

theorem conj {p q : (α → K) → Prop} (hp : D p) (hq : D q) : D fun v => p v ∧ q v :=
  hp.inter hq

theorem impl {p q : (α → K) → Prop} (hp : D p) (hq : D q) : D fun v => p v → q v := by
  have h := hp.compl.union hq
  convert h using 1
  ext x
  simp [or_iff_not_imp_left]

theorem allIdx [Finite β] {p : (α → K) → β → Prop} (h : ∀ i, D fun v => p v i) :
    D fun v => ∀ i, p v i := by
  simp only [D, Set.ofPred_forall]
  exact Set.definable_iInter_of_finite h

theorem allVec [Finite β] (p : (α → K) → (β → K) → Prop)
    (h : D fun v : α ⊕ β → K => p (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    D fun v => ∀ x, p v x := by
  simpa only [D, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] using h.forall_of_finite

theorem someVec [Finite β] (p : (α → K) → (β → K) → Prop)
    (h : D fun v : α ⊕ β → K => p (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    D fun v => ∃ x, p v x := by
  simpa only [D, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] using h.exists_of_finite

variable [Field K] [LinearOrder K] [IsOrderedRing K] (a : Agrees K)
variable {f g : (α → K) → K}

include a in
theorem add (hf : Td f) (hg : Td g) : Td fun v => f v + g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Functions.apply₂ (L := L[[(Set.univ : Set K)]]) (Sum.inl fAdd) s t, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₂]
  exact (a.add _ _).symm

include a in
theorem mul (hf : Td f) (hg : Td g) : Td fun v => f v * g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Functions.apply₂ (L := L[[(Set.univ : Set K)]]) (Sum.inl fMul) s t, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₂]
  exact (a.mul _ _).symm

include a in
theorem neg (hf : Td f) : Td fun v => -f v := by
  obtain ⟨s,rfl⟩ := hf
  refine ⟨Functions.apply₁ (L := L[[(Set.univ : Set K)]]) (Sum.inl fNeg) s, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₁]
  exact (a.neg _).symm

include a in
theorem sub (hf : Td f) (hg : Td g) : Td fun v => f v - g v := by
  simpa only [sub_eq_add_neg] using add a hf (neg a hg)

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem exp (hf : Td f) : Td fun v => E (f v) := by
  obtain ⟨s,rfl⟩ := hf
  refine ⟨Functions.apply₁ (L := L[[(Set.univ : Set K)]]) (Sum.inl fExp) s, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₁]
  rfl

include a in
theorem le (hf : Td f) (hg : Td g) : D fun v => f v ≤ g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Relations.formula₂ (L := L[[(Set.univ : Set K)]]) (Sum.inl rLe) s t, ?_⟩
  ext v
  erw [Set.mem_ofPred_eq, Set.mem_ofPred, Formula.realize_rel₂]
  exact (a.le _ _).symm

include a in
theorem absle (hf : Td f) (hg : Td g) : D fun v => |f v| ≤ g v := by
  simp only [abs_le]
  exact conj (le a (neg a hg) hf) (le a hf hg)

include a in
theorem sum {u : (α → K) → β → K} (s : Finset β) (hu : ∀ i, Td fun v => u v i) :
    Td fun v => ∑ i ∈ s, u v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (0 : K))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact add a (hu i) ih

include a in
theorem poly {z : (α → K) → β → K} (hz : ∀ i, Td fun v => z v i)
    (p : MvPolynomial β ℚ) : Td fun v => aeval (z v) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simp only [aeval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact add a hp hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact mul a hp (hz i)

include a in
theorem newtonTerm (g : Fin l → Fin n) (P : Equations n l)
    (B : Matrix (Fin n) (Fin n) K) (u : Fin n → α) (i : Fin n) :
    Td fun v : α → K => (v ∘ u) i - B.mulVec (system E g P (v ∘ u)) i := by
  apply sub a (var (u i))
  refine sum a (u := fun v j => B i j * system E g P (v ∘ u) j) Finset.univ ?_
  intro j
  apply mul a (const (B i j))
  refine poly a (z := fun v => graph E g (v ∘ u)) ?_ (P j)
  rintro (k|k)
  · exact var (u k)
  · exact exp (var (u (g k)))

end Defs
end TarskiDC
