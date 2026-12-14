import SignedPair

/-! Extend an exponential-polynomial system by one ordinary variable.
The mask and Jacobian lemmas are used both for reciprocal witnesses
and for the two determinant guards. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] {n : ℕ}

def append {α : Type} (x : Fin n → α) (z : α) : Fin (n+1) → α := Fin.snoc x z

@[simp] theorem append_old {α : Type} (x : Fin n → α) (z : α) (i : Fin n) :
    append x z i.castSucc = x i := by simp [append]
@[simp] theorem append_last {α : Type} (x : Fin n → α) (z : α) :
    append x z (Fin.last n) = z := by simp [append]

def baseVec {α : Type} (y : Fin (n+1) → α) : Fin n → α := y ∘ Fin.castSucc

@[simp] theorem baseVec_append {α : Type} (x : Fin n → α) (z : α) :
    baseVec (append x z) = x := funext fun _ => append_old _ _ _

def plusOne (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) :=
  ((Equiv.refl _).sumCongr (Equiv.ofUnique _ _)).trans finSumFinEquiv

@[simp] theorem plusOne_left (i : Fin n) : plusOne n (.inl i) = i.castSucc := by
  simp [plusOne]; rfl
@[simp] theorem plusOne_right (u : Unit) : plusOne n (.inr u) = Fin.last n := by
  cases u; rfl

theorem slots_append (s : Fin n → Bool) : slots (append s false) = slots s := by
  unfold slots
  symm
  apply Finset.card_bij (fun i _ => i.castSucc)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.castSucc_injective _ h
  · intro j hj
    have hj := (Finset.mem_filter.mp hj).2
    cases j using Fin.lastCases with
    | last => simp at hj
    | cast j => exact ⟨j, by simpa using hj, rfl⟩

def off (s : Fin n → Bool) (j : Fin n) := Function.update s j false

theorem slots_off (s : Fin n → Bool) (j : Fin n) (hj : s j = true) :
    slots (off s j) < slots s := by
  unfold slots
  apply Finset.card_lt_card
  constructor
  · intro i hi
    have hi := (Finset.mem_filter.mp hi).2
    by_cases h : i = j
    · subst i; simp [off] at hi
    simpa [off,h] using hi
  · intro he
    have := he (show j ∈ Finset.univ.filter (fun i => s i = true) by simp [hj])
    have := (Finset.mem_filter.mp this).2
    simp [off] at this

def raise : Poly M n →+* Poly M (n+1) :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i.castSucc)) (fun i => X (.inr i.castSucc)))

@[simp] theorem raise_X (i : Fin n) :
    raise (M := M) (X (.inl i)) = X (.inl i.castSucc) := by simp [raise]
@[simp] theorem raise_Y (i : Fin n) :
    raise (M := M) (X (.inr i)) = X (.inr i.castSucc) := by simp [raise]
@[simp] theorem raise_C (a : M) : raise (n := n) (C a) = C a := by simp [raise]

theorem clean_raise (s : Fin n → Bool) {p : Poly M n} (hp : Clean s p) :
    Clean (append s false) (raise p) := by
  have h (q : Poly M n) : prune (append s false) (raise q) = raise (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i => cases h : s i <;> simp [hp,h]
  rw [Clean,h,show prune s p = p from hp]

variable (f : M →+* K) (d : K → K)

theorem grad_mul (p q : Poly M n) (x : Fin n → K) (j : Fin n) :
    grad f d (p*q) x j = grad f d p x j * ev f d q x + ev f d p x * grad f d q x j := by
  simp [grad, ev, pderiv_mul]
  ring

theorem grad_add (p q : Poly M n) (x : Fin n → K) (j : Fin n) :
    grad f d (p+q) x j = grad f d p x j + grad f d q x j := by
  simp [grad, ev]
  ring

theorem grad_sub (p q : Poly M n) (x : Fin n → K) (j : Fin n) :
    grad f d (p-q) x j = grad f d p x j - grad f d q x j := by
  simp [grad, ev]
  ring

@[simp] theorem grad_C (a : M) (x : Fin n → K) (j : Fin n) :
    grad f d (C a) x j = 0 := by simp [grad,ev]

@[simp] theorem grad_X (i : Fin n) (x : Fin n → K) (j : Fin n) :
    grad f d (X (.inl i)) x j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [grad,ev,h,Ne.symm,eq_comm]

@[simp] theorem grad_Y (i : Fin n) (x : Fin n → K) (j : Fin n) :
    grad f d (X (.inr i)) x j = if i = j then d (x j) else 0 := by
  by_cases h : i = j <;> simp [grad,ev,h,Ne.symm,eq_comm]

theorem ev_raise (p : Poly M n) (y : Fin (n+1) → K) :
    ev f d (raise p) y = ev f d p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add p q hp hq => simp only [map_add,ev,eval₂_add] at *; rw [hp,hq]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul,raise_X,raise_Y,ev,eval₂_mul] at * <;>
      rw [hp] <;> simp [graph,baseVec]

theorem grad_raise (p : Poly M n) (y : Fin (n+1) → K) (j : Fin n) :
    grad f d (raise p) y j.castSucc = grad f d p (baseVec y) j := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,grad_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,grad_mul,grad_mul,hp,ev_raise,ev_raise]
    cases i <;> simp [baseVec]

theorem grad_raise_last (p : Poly M n) (y : Fin (n+1) → K) :
    grad f d (raise p) y (Fin.last n) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [grad_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,grad_mul,hp]
    cases i <;> simp

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.grad_raise
