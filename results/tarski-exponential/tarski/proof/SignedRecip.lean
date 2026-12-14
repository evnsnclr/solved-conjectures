import SignedExtend

/-! Adjoin one reciprocal with an inactive exponential slot. The new
Jacobian is block triangular with the denominator on the diagonal.
The extension also preserves the projected-curve format. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift Matrix
variable {M K : Type} [Field M] [Field K] {n : ℕ}
variable (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n) (q : Poly M n)

def recipEq : Poly M (n+1) := X (.inl (Fin.last n)) * raise q - C 1
def recip : Fin (n+1) → Poly M (n+1) := append (fun i => raise (P i)) (recipEq q)
def recipVec (x : Fin n → K) : Fin (n+1) → K := append x (ev f d q x)⁻¹

@[simp] theorem recip_old (i : Fin n) : recip P q i.castSucc = raise (P i) := append_old _ _ _
@[simp] theorem recip_last : recip P q (Fin.last n) = recipEq q := append_last _ _

theorem ev_recipEq (y : Fin (n+1) → K) :
    ev f d (recipEq q) y = y (Fin.last n) * ev f d q (baseVec y) - 1 := by
  rw [← ev_raise]
  simp [recipEq,ev,graph]

theorem recip_clean {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hq : Clean s q) :
    ∀ i, Clean (append s false) (recip P q i) := by
  intro i
  cases i using Fin.lastCases with
  | cast i => rw [recip_old]; exact clean_raise s (hP i)
  | last =>
    rw [recip_last,Clean,recipEq,map_sub,map_mul,prune_X,prune_C,
      show prune (append s false) (raise q) = raise q from clean_raise s hq]

theorem recip_update (p : Poly M n) :
    Function.update (recip P q) k.castSucc (raise p) = recip (Function.update P k p) q := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [(Fin.castSucc_ne_last k).symm]
  | cast i =>
    by_cases h : i = k
    · subst i; simp
    · simp [h]

theorem recip_coord (hk : P k = X (.inl k)) : recip P q k.castSucc = X (.inl k.castSucc) := by
  simp [hk]

theorem det_recip (y : Fin (n+1) → K) :
    (jac f d (recip P q) y).det = (jac f d P (baseVec y)).det * ev f d q (baseVec y) := by
  let G : Matrix Unit (Fin n) K := Matrix.of fun _ i => grad f d (recipEq q) y i.castSucc
  let R : Matrix Unit Unit K := Matrix.of fun _ _ => ev f d q (baseVec y)
  have hdet : R.det = ev f d q (baseVec y) := by rw [Matrix.det_unique]; rfl
  have h : (jac f d (recip P q) y).submatrix (plusOne n) (plusOne n) =
      Matrix.fromBlocks (jac f d P (baseVec y)) 0 G R := by
    ext i j
    cases i <;> cases j <;> simp [jac,G,R,grad_raise,grad_raise_last]
    simp [recipEq,grad_sub,grad_mul,grad_raise_last,ev_raise]
    simp [grad,ev]
  rw [← Matrix.det_submatrix_equiv_self (plusOne n),h,Matrix.det_fromBlocks_zero₁₂,hdet]

theorem D_recip (p : Poly M n) (y : Fin (n+1) → K) :
    ev f d (D (recip P q) k.castSucc (raise p)) y =
      ev f d (D P k p) (baseVec y) * ev f d q (baseVec y) := by
  rw [D,D,recip_update,ev_detPoly,det_recip,ev_detPoly]

theorem recip_zeros {x : Fin n → K} (hp : ∀ i, ev f d (P i) x = 0)
    (hq : ev f d q x ≠ 0) : ∀ i, ev f d (recip P q i) (recipVec f d q x) = 0 := by
  intro i
  cases i using Fin.lastCases with
  | cast i => simp [recipVec,ev_raise,hp]
  | last => simp [recipVec,ev_recipEq,inv_mul_cancel₀ hq]

theorem recip_curve {x : Fin n → K} (hx : x ∈ curve f d P k)
    (hq : ev f d q x ≠ 0) : recipVec f d q x ∈ curve f d (recip P q) k.castSucc := by
  intro i hi
  cases i using Fin.lastCases with
  | cast i =>
    have hi' : i ≠ k := fun h => hi (congrArg Fin.castSucc h)
    simp [recipVec,ev_raise,hx i hi']
  | last => simp [recipVec,ev_recipEq,inv_mul_cancel₀ hq]

theorem of_recip_curve {y : Fin (n+1) → K} (hy : y ∈ curve f d (recip P q) k.castSucc) :
    baseVec y ∈ curve f d P k ∧ ev f d q (baseVec y) ≠ 0 := by
  constructor
  · intro i hi
    have h := hy i.castSucc (by simpa using hi)
    simpa [ev_raise] using h
  · have h := hy (Fin.last n) (Fin.castSucc_ne_last k).symm
    rw [recip_last,ev_recipEq,sub_eq_zero] at h
    exact right_ne_zero_of_mul_eq_one h

theorem recip_regular {s : Fin n → Bool} {x : Fin n → K} (hx : RegularOn f d s x)
    (hclean : Clean s q) (hq : ev f d q x ≠ 0) :
    RegularOn f d (append s false) (recipVec f d q x) := by
  obtain ⟨P,hP,hz,hr⟩ := hx
  refine ⟨recip P q,recip_clean _ _ hP hclean,recip_zeros _ _ _ _ hz hq,?_⟩
  rw [det_recip,recipVec,baseVec_append]
  exact mul_ne_zero hr hq

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.recip_regular
#print axioms TarskiDC.Reg.Signed.D_recip
