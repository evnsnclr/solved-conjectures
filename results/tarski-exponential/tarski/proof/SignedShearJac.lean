import SignedShear
import GuardDeterminant

/-! The lower projection determinant varies affinely in the shear.
On restoring the exponential, the augmented Jacobian recovers the
original determinant exactly. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift Matrix TarskiGuard
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (d : K → K) (j : Fin n) (c : M)
    {y : Fin (n+1) → K}

theorem grad_shear (h : ev f d (restore j c) y = 0) (p : Poly M n) (k : Fin n) :
    grad f d (shear j c p) y k.castSucc = grad f d p (baseVec y) k +
      (if k = j then slope f d j c y else 0) * dy f d j p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dy,ev]
  | add p q hp hq =>
    rw [map_add,grad_add,grad_add,dy_add,hp,hq]
    ring
  | mul_X p i hp =>
    rw [map_mul,grad_mul,grad_mul,dy_mul,hp,grad_shear_X,ev_shear _ _ _ _ h,ev_shear _ _ _ _ h]
    ring

theorem grad_shear_last (h : ev f d (restore j c) y = 0) (p : Poly M n) :
    grad f d (shear j c p) y (Fin.last n) = dy f d j p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dy,ev]
  | add p q hp hq => rw [map_add,grad_add,dy_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,grad_mul,dy_mul,hp,grad_shear_X_last,ev_shear _ _ _ _ h,ev_shear _ _ _ _ h]

variable (P : Fin n → Poly M n)

def freed : Fin (n+1) → Poly M (n+1) :=
  append (fun i => shear j c (P i)) (X (.inl (Fin.last n)))

def extraCol (x : Fin n → K) := fun i => dy f d j (P i) x

def lowerA (y : Fin (n+1) → K) :=
  restored (jac f d P (baseVec y)) (extraCol f d j P (baseVec y)) j (slope f d j c y)

theorem freed_old (h : ev f d (restore j c) y = 0) (i k : Fin n) :
    grad f d (shear j c (P i)) y k.castSucc = lowerA f d j c P y i k := by
  rw [grad_shear _ _ _ _ h]
  by_cases hk : k = j
  · subst k; simp [lowerA,restored,jac,extraCol]
  simp [lowerA,restored,hk,jac]

theorem det_freed (h : ev f d (restore j c) y = 0) :
    (jac f d (freed j c P) y).det = (lowerA f d j c P y).det := by
  have hmat : (jac f d (freed j c P) y).submatrix (plusOne n) (plusOne n) =
      withGraph (lowerA f d j c P y) (extraCol f d j P (baseVec y)) j 0 := by
    ext i k
    cases i with
    | inl i =>
      cases k with
      | inl k => simp [jac,freed,withGraph,freed_old f d j c P h]
      | inr u => simp [jac,freed,withGraph,extraCol,grad_shear_last _ _ _ _ h]
    | inr u =>
      cases k with
      | inl k => simp [jac,freed,withGraph,(Fin.castSucc_ne_last k).symm]
      | inr v => simp [jac,freed,withGraph,Subsingleton.elim u v]
  rw [← Matrix.det_submatrix_equiv_self (plusOne n),hmat,det_withGraph,det_restored]
  simp

theorem inv_shear (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (z : K) :
    restored (restored A b j z) b j (-z) = A := by
  ext i k
  by_cases hk : k = j
  · subst k; simp [restored]
  simp [restored,hk]

theorem det_restore (h : ev f d (restore j c) y = 0) :
    ev f d (D (freed j c P) (Fin.last n) (restore j c)) y =
      ev f d (shear j c (detPoly P)) y := by
  let Q := Function.update (freed j c P) (Fin.last n) (restore j c)
  have hmat : (jac f d Q y).submatrix (plusOne n) (plusOne n) =
      withGraph (lowerA f d j c P y) (extraCol f d j P (baseVec y)) j (-slope f d j c y) := by
    ext i k
    cases i with
    | inl i =>
      cases k with
      | inl k => simp [jac,Q,freed,withGraph,freed_old f d j c P h]
      | inr u => simp [jac,Q,freed,withGraph,extraCol,grad_shear_last _ _ _ _ h]
    | inr u =>
      cases k with
      | inl k => simp [jac,Q,withGraph,grad_restore]
      | inr v => simp [jac,Q,withGraph,grad_restore_last,Subsingleton.elim u v]
  rw [D,ev_detPoly,← Matrix.det_submatrix_equiv_self (plusOne n),hmat,det_withGraph,
    lowerA,inv_shear,ev_shear _ _ _ _ h,ev_detPoly]

theorem det_initial (x : Fin n → K) :
    (jac f d (freed j c P) (shearVec f d j c x)).det =
    (jac f d P x).det + (f c - d (x j)) * ((jac f d P x).updateCol j (extraCol f d j P x)).det := by
  rw [det_freed f d j c P (shearVec_zero f d j c x),lowerA,det_restored]
  simp [shearVec,slope]

theorem choose_shear {x : Fin n → K} (hr : (jac f d P x).det ≠ 0) :
    ∃ c : M, (jac f d (freed j c P) (shearVec f d j c x)).det ≠ 0 := by
  by_cases h : (jac f d (freed j 0 P) (shearVec f d j 0 x)).det = 0
  · refine ⟨1,?_⟩
    rw [det_initial,map_zero] at h
    rw [det_initial,map_one]
    intro hn
    have hz : ((jac f d P x).updateCol j (extraCol f d j P x)).det = 0 := by
      linear_combination hn - h
    rw [hz,mul_zero,add_zero] at h
    exact hr h
  exact ⟨0,h⟩

theorem freed_clean {s : Fin n → Bool} (hj : s j = true) (hP : ∀ i, Clean s (P i)) :
    ∀ i, Clean (append (off s j) false) (freed j c P i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simp [freed,Clean]
  | cast i => rw [freed,append_old]; exact clean_shear j c s hj (hP i)

theorem freed_active {s : Fin n → Bool} (hj : s j = true) (hP : ∀ i, Clean s (P i)) :
    ∀ i, Clean (append s false) (freed j c P i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simp [freed,Clean]
  | cast i => rw [freed,append_old]; exact active_shear j c s hj (hP i)

theorem freed_curve {x : Fin n → K} (hx : ∀ i, ev f d (P i) x = 0) :
    shearVec f d j c x ∈ curve f d (freed j c P) (Fin.last n) := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast i =>
    rw [freed,append_old,ev_shear _ _ _ _ (shearVec_zero f d j c x),shearVec,baseVec_append,hx]

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.det_restore
#print axioms TarskiDC.Reg.Signed.choose_shear
