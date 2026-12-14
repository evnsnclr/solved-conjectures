import SignedExtend

/-! Free the jth exponential as w + c xⱼ. A shear by c = 0 or 1
keeps all old coordinates as ordinary projections and allows the same
distinguished coordinate w in every case. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (d : K → K) (j : Fin n) (c : M)

def zPoly : Poly M (n+1) := X (.inl (Fin.last n)) + C c * X (.inl j.castSucc)
def restore : Poly M (n+1) := zPoly j c - X (.inr j.castSucc)
def shear : Poly M n →+* Poly M (n+1) :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i.castSucc))
    (fun i => if i = j then zPoly j c else X (.inr i.castSucc)))

@[simp] theorem shear_X (i : Fin n) :
    shear j c (X (.inl i)) = X (.inl i.castSucc) := by simp [shear]
@[simp] theorem shear_Y (i : Fin n) :
    shear j c (X (.inr i)) = if i = j then zPoly j c else X (.inr i.castSucc) := by simp [shear]
@[simp] theorem shear_C (a : M) : shear j c (C a) = C a := by simp [shear]

theorem clean_restore (s : Fin n → Bool) (hj : s j = true) :
    Clean (append s false) (restore j c) := by simp [Clean,restore,zPoly,hj]

theorem clean_shear (s : Fin n → Bool) (hj : s j = true) {p : Poly M n} (hp : Clean s p) :
    Clean (append (off s j) false) (shear j c p) := by
  have h (q : Poly M n) :
      prune (append (off s j) false) (shear j c q) = shear j c (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i =>
        by_cases h : i = j
        · subst i; simp [hp,hj,zPoly]
        unfold off at hp; cases hi : s i <;> simp [hp,h,off,hi]
  rw [Clean,h,show prune s p = p from hp]

theorem active_shear (s : Fin n → Bool) (hj : s j = true) {p : Poly M n} (hp : Clean s p) :
    Clean (append s false) (shear j c p) := by
  have h (q : Poly M n) :
      prune (append s false) (shear j c q) = shear j c (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i =>
        by_cases h : i = j
        · subst i; simp [hp,hj,zPoly]
        cases hi : s i <;> simp [hp,h,hi]
  rw [Clean,h,show prune s p = p from hp]

def shearVec (x : Fin n → K) : Fin (n+1) → K := append x (d (x j) - f c * x j)

theorem ev_restore (y : Fin (n+1) → K) :
    ev f d (restore j c) y = ev f d (zPoly j c) y - d (y j.castSucc) := by
  simp [restore,ev,graph]

theorem shearVec_zero (x : Fin n → K) : ev f d (restore j c) (shearVec f d j c x) = 0 := by
  simp [restore,zPoly,ev,graph,shearVec]

variable {y : Fin (n+1) → K}
theorem ev_shear (h : ev f d (restore j c) y = 0) (p : Poly M n) :
    ev f d (shear j c p) y = ev f d p (baseVec y) := by
  rw [ev_restore,sub_eq_zero] at h
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp only [map_add,ev,eval₂_add] at *; rw [hp,hq]
  | mul_X p i hp =>
    have he : ev f d (shear j c (X i)) y = ev f d (X i) (baseVec y) := by
      cases i with
      | inl i => simp [baseVec]
      | inr i =>
        by_cases hi : i = j
        · subst i; simp [baseVec,h]
        simp [hi,baseVec]
    rw [map_mul]
    simp only [ev,eval₂_mul] at *
    rw [hp,he]

def slope (y : Fin (n+1) → K) := f c - d (y j.castSucc)

def dy (p : Poly M n) (x : Fin n → K) := ev f d (pderiv (.inr j) p) x

theorem dy_mul (p q : Poly M n) (x : Fin n → K) :
    dy f d j (p*q) x = dy f d j p x * ev f d q x + ev f d p x * dy f d j q x := by
  simp [dy,ev]
  ring

theorem dy_add (p q : Poly M n) (x : Fin n → K) :
    dy f d j (p+q) x = dy f d j p x + dy f d j q x := by
  simp [dy,ev]

theorem grad_shear_X (y : Fin (n+1) → K) (i : Coordinates n n) (k : Fin n) :
    grad f d (shear j c (X i)) y k.castSucc = grad f d (X i) (baseVec y) k +
      (if k = j then slope f d j c y else 0) * dy f d j (X i) (baseVec y) := by
  cases i with
  | inl i => simp [dy,ev]
  | inr i =>
    by_cases hi : i = j
    · subst i
      by_cases hk : k = j
      · subst k
        simp [zPoly,grad_add,grad_mul,dy,ev,slope,baseVec,(Fin.castSucc_ne_last j).symm]
      simp [zPoly,grad_add,grad_mul,hk,Ne.symm hk,(Fin.castSucc_ne_last k).symm]
    simp [hi,dy,ev,baseVec,Ne.symm hi]

theorem grad_shear_X_last (y : Fin (n+1) → K) (i : Coordinates n n) :
    grad f d (shear j c (X i)) y (Fin.last n) = dy f d j (X i) (baseVec y) := by
  cases i with
  | inl i => simp [dy,ev]
  | inr i =>
    by_cases hi : i = j
    · subst i; simp [zPoly,grad_add,grad_mul,dy,ev]
    simp [hi,dy,ev,Ne.symm hi]

theorem grad_restore (y : Fin (n+1) → K) (k : Fin n) :
    grad f d (restore j c) y k.castSucc = if k = j then slope f d j c y else 0 := by
  by_cases hk : k = j
  · subst k
    simp [restore,zPoly,grad_sub,grad_add,grad_mul,slope,ev,(Fin.castSucc_ne_last j).symm]
  simp [restore,zPoly,grad_sub,grad_add,grad_mul,hk,Ne.symm hk,(Fin.castSucc_ne_last k).symm]

theorem grad_restore_last (y : Fin (n+1) → K) :
    grad f d (restore j c) y (Fin.last n) = 1 := by
  simp [restore,zPoly,grad_sub,grad_add,grad_mul]

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.grad_shear_X
