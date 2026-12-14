import GeneralJac
import Extreme

/-!
A proper rational objective on the regular locus of a finite system over an
arbitrary coefficient field. The admissible point minimizes the objective,
then a chosen coordinate among all minimizers. Its defining coefficients
do not need to be cofinal in the ambient ordered field.
-/
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N : Type} [Field M] [Field N] {n : ℕ}
    (f : M →+* N) (d : N → N) (S : Finset (Poly M n)) (P : Fin n → Poly M n)

def good (x : Fin n → N) : Prop :=
  (∀ p ∈ S, ev f d p x = 0) ∧ (jac f d P x).det ≠ 0

def denPoly (P : Fin n → Poly M n) := detPoly P ^ 2

def numPoly (P : Fin n → Poly M n) :=
  1 + (∑ i : Fin n, (X (.inl i) : Poly M n) ^ 2) * denPoly P

def weight (x : Fin n → N) : N := ev f d (numPoly P) x / ev f d (denPoly P) x

theorem ev_den (x : Fin n → N) : ev f d (denPoly P) x = (jac f d P x).det ^ 2 := by
  rw [← ev_detPoly]
  exact eval₂_pow _ _

theorem ev_num (x : Fin n → N) : ev f d (numPoly P) x =
    1 + (∑ i : Fin n, x i ^ 2) * (jac f d P x).det ^ 2 := by
  rw [← ev_den]
  simp [ev, numPoly, graph]

variable [LinearOrder N] [IsOrderedRing N]

def cap (b : N) : Set (Fin n → N) :=
  {x | (∀ p ∈ S, ev f d p x = 0) ∧ ev f d (numPoly P) x ≤ b * ev f d (denPoly P) x}

theorem cap_iff (b : N) (x : Fin n → N) :
    x ∈ cap f d S P b ↔ good f d S P x ∧ weight f d P x ≤ b := by
  by_cases hx : (jac f d P x).det = 0
  · simp [cap, ev_num, ev_den, hx, good, zero_lt_one.not_ge]
  have hp : 0 < ev f d (denPoly P) x := by rw [ev_den]; exact sq_pos_of_ne_zero hx
  simp only [cap, Set.mem_ofPred_eq, good, weight, div_le_iff₀ hp, hx, ne_eq,
    not_false_eq_true, and_true]

theorem cap_box (b : N) (x : Fin n → N) (hx : x ∈ cap f d S P b) (i : Fin n) :
    -(b + 1) ≤ x i ∧ x i ≤ b + 1 := by
  have hp := sq_pos_of_ne_zero ((cap_iff f d S P b x).mp hx).1.2
  have h := hx.2
  rw [ev_num, ev_den] at h
  have hs : ∑ j : Fin n, x j ^ 2 ≤ b := by
    apply le_of_mul_le_mul_right _ hp
    exact (le_add_of_nonneg_left zero_le_one).trans h
  have hi : x i ^ 2 ≤ b :=
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hs
  constructor
  · nlinarith only [hi, sq_nonneg (x i + 1), sq_nonneg (x i)]
  · nlinarith only [hi, sq_nonneg (x i - 1), sq_nonneg (x i)]

variable [L.Structure N] {α : Type}

theorem ev_term (ha : Agrees N) (p : Poly M n) (u : Fin n → α) :
    Defs.Td fun v : α → N => ev f E p (v ∘ u) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂_C]; exact Defs.const _
  | add p q hp hq => simp only [eval₂_add]; exact Defs.add ha hp hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    apply Defs.mul ha hp
    cases i with
    | inl i => exact Defs.var (u i)
    | inr i => exact Defs.exp (Defs.var (u i))

theorem cap_def (ha : Agrees N) (u : Fin n → α) {b : (α → N) → N} (hb : Defs.Td b) :
    Defs.D fun v => v ∘ u ∈ cap f E S P (b v) := by
  apply Defs.conj
  · have hq : Defs.D fun v : α → N => ∀ p : ↥S, ev f E p.val (v ∘ u) = 0 := by
      apply Defs.allIdx
      intro p
      simp only [le_antisymm_iff]
      exact Defs.conj (Defs.le ha (ev_term f ha p.val u) (Defs.const 0))
        (Defs.le ha (Defs.const 0) (ev_term f ha p.val u))
    simpa only [Finset.forall_coe] using hq
  · exact Defs.le ha (ev_term f ha (numPoly P) u)
      (Defs.mul ha hb (ev_term f ha (denPoly P) u))

variable [TopologicalSpace N] [OrderTopology N]

omit [L.Structure N] in
theorem ev_cont (hd : Continuous d) (p : Poly M n) : Continuous (ev f d p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    apply hp.mul
    cases i with
    | inl i => exact continuous_apply i
    | inr i => exact hd.comp (continuous_apply i)

omit [L.Structure N] in
theorem cap_closed (hd : Continuous d) (b : N) : IsClosed (cap f d S P b) := by
  apply IsClosed.inter (s₁ := {x | ∀ p ∈ S, ev f d p x = 0})
    (s₂ := {x | ev f d (numPoly P) x ≤ b * ev f d (denPoly P) x})
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (ev_cont f d hd p) continuous_const
  · exact isClosed_le (ev_cont f d hd _) (continuous_const.mul (ev_cont f d hd _))

theorem best (ha : Agrees N) (dc : DC N) (hd : Continuous (E : N → N))
    (k : Fin n) (x : Fin n → N) (hx : good f E S P x) :
    ∃ a, good f E S P a ∧
      (∀ y, good f E S P y → weight f E P a ≤ weight f E P y) ∧
      (∀ y, good f E S P y → weight f E P y = weight f E P a → a k ≤ y k) := by
  let b := weight f E P x
  have hne : (cap f E S P b).Nonempty := ⟨x, (cap_iff ..).mpr ⟨hx, le_rfl⟩⟩
  have aux : Extreme.level (cap f E S P b) (weight f E P) =
      fun c => cap f E S P b ∩ cap f E S P c := by
    ext c y
    simp only [Extreme.level, Set.mem_ofPred_eq, Set.mem_inter_iff, cap_iff]
    tauto
  have hdef : Nested.Family (Extreme.level (cap f E S P b) (weight f E P)) := by
    rw [aux]
    exact Defs.conj (cap_def f S P ha Sum.inr (Defs.const b))
      (cap_def f S P ha Sum.inr (Defs.var (Sum.inl 0)))
  have hcl : ∀ r, IsClosed (Extreme.level (cap f E S P b) (weight f E P) r) := by
    rw [aux]
    exact fun r => (cap_closed f E S P hd b).inter (cap_closed f E S P hd r)
  obtain ⟨z, hz, hmin⟩ := Extreme.minimum_sublevels ha dc (cap_box f E S P b) hne hdef hcl
  obtain ⟨hgz, hzb⟩ := (cap_iff ..).mp hz
  let c := weight f E P z
  have hzmin (y) (hy : good f E S P y) : c ≤ weight f E P y := by
    by_cases h : weight f E P y ≤ b
    · exact hmin y ((cap_iff ..).mpr ⟨hy, h⟩)
    · exact hzb.trans (le_of_not_ge h)
  have hne' : (cap f E S P c).Nonempty := ⟨z, (cap_iff ..).mpr ⟨hgz, le_rfl⟩⟩
  have hd' : (Set.univ : Set N).Definable L (cap f E S P c) :=
    cap_def f S P ha id (Defs.const c)
  obtain ⟨a, ha', ham⟩ := Extreme.minimum (f := fun y => y k) ha dc
    (cap_box f E S P c) hne' hd' (cap_closed f E S P hd c)
    (Set.DefinableFun.proj L) (continuous_apply k).continuousOn
  obtain ⟨hga, hac⟩ := (cap_iff ..).mp ha'
  refine ⟨a, hga, fun y hy => hac.trans (hzmin y hy), fun y hy h => ?_⟩
  exact ham y ((cap_iff ..).mpr ⟨hy, h.trans_le hac⟩)

end TarskiDC.Reg
#print axioms TarskiDC.Reg.best
