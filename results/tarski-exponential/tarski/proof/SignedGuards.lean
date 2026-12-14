import SignedRecip

/-! Determinant guards for the lower projected curve and the restored
equations. The first reciprocal denominator is the formal restored
determinant D. The second is the squared projected determinant J².
Compare Berarducci–Gallinaro, arXiv:2603.08365v3, 12.1–12.2 and
Wilkie (1996), §7. The two guards are implemented separately. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n) (q g : Poly M n)

def guarded : Fin (n+2) → Poly M (n+2) :=
  recip (recip P q) (raise (detPoly P ^ 2))

def guardedVec (x : Fin n → K) :=
  recipVec f d (raise (detPoly P ^ 2)) (recipVec f d q x)

def twice (i : Fin n) : Fin (n+2) := i.castSucc.castSucc

theorem guarded_coord (hk : P k = X (.inl k)) :
    guarded P q (twice k) = X (.inl (twice k)) := by
  simp [guarded,twice,hk]

theorem guarded_clean {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hq : Clean s q) :
    ∀ i, Clean (append (append s false) false) (guarded P q i) := by
  apply recip_clean _ _ (recip_clean _ _ hP hq)
  apply clean_raise
  rw [Clean,map_pow,show prune s (detPoly P) = _ from clean_det s hP]

theorem ev_sq_det (x : Fin n → K) :
    ev f d (detPoly P ^ 2) x = (jac f d P x).det ^ 2 := by
  rw [← ev_detPoly]
  simp [ev]

theorem guarded_curve {x : Fin n → K} (hx : x ∈ curve f d P k)
    (hq : ev f d q x ≠ 0) (hr : (jac f d P x).det ≠ 0) :
    guardedVec f d P q x ∈ curve f d (guarded P q) (twice k) := by
  apply recip_curve _ _ _ _ _ (recip_curve f d P k q hx hq)
  rw [ev_raise,recipVec,baseVec_append,ev_sq_det]
  exact pow_ne_zero 2 hr

theorem guarded_conditions {y : Fin (n+2) → K}
    (hy : y ∈ curve f d (guarded P q) (twice k)) :
    baseVec (baseVec y) ∈ curve f d P k ∧ ev f d q (baseVec (baseVec y)) ≠ 0 ∧
      (jac f d P (baseVec (baseVec y))).det ≠ 0 := by
  obtain ⟨hz,hr⟩ := of_recip_curve f d (recip P q) k.castSucc (raise (detPoly P ^ 2)) hy
  obtain ⟨hx,hq⟩ := of_recip_curve f d P k q hz
  rw [ev_raise,ev_sq_det] at hr
  exact ⟨hx,hq,fun h => hr (by simp [h])⟩

theorem guarded_regular (y : Fin (n+2) → K)
    (hy : y ∈ curve f d (guarded P q) (twice k)) :
    (jac f d (guarded P q) y).det ≠ 0 := by
  obtain ⟨_,hq,hr⟩ := guarded_conditions f d P k q hy
  rw [guarded,det_recip,det_recip,ev_raise,ev_sq_det]
  exact mul_ne_zero (mul_ne_zero hr hq) (pow_ne_zero 2 hr)

theorem guarded_restored [LinearOrder K] [IsOrderedRing K]
    (hm : ∀ x, ev f d g x = 0 → ev f d (D P k g) x = ev f d q x)
    (y : Fin (n+2) → K) (hy : y ∈ curve f d (guarded P q) (twice k))
    (hg : ev f d (raise (raise g)) y = 0) :
    0 < ev f d (D (guarded P q) (twice k) (raise (raise g))) y := by
  obtain ⟨_,hq,hr⟩ := guarded_conditions f d P k q hy
  rw [ev_raise,ev_raise] at hg
  rw [guarded,twice,D_recip,D_recip,ev_raise,ev_sq_det,hm _ hg,← sq]
  exact mul_pos (sq_pos_of_ne_zero hq) (sq_pos_of_ne_zero hr)

@[simp] theorem guardedVec_old (x : Fin n → K) (i : Fin n) :
    guardedVec f d P q x (twice i) = x i := by
  simp [guardedVec,recipVec,twice]

theorem ev_guardedVec (x : Fin n → K) :
    ev f d (raise (raise g)) (guardedVec f d P q x) = ev f d g x := by
  simp [ev_raise,guardedVec,recipVec]

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.guarded_regular
#print axioms TarskiDC.Reg.Signed.guarded_restored
