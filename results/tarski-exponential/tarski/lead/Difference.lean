import StandardLift
import Residue

/-! Uniqueness of regular lifts via normalized differences.
No completeness or nonstandard differentiability is assumed. -/
noncomputable section
open ArchimedeanClass MvPolynomial
namespace TarskiLift
variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]
  {ι : Type} [Fintype ι] {F : K → K} {n l : ℕ}

theorem fd_poly (z w : ι → K) (d : K) (hz : ∀ i, 0 ≤ mk (z i))
    (hw : ∀ i, 0 ≤ mk (w i)) (he : stdPart ∘ w = stdPart ∘ z)
    (hd : ∀ i, 0 ≤ mk ((z i - w i) / d)) (p : MvPolynomial ι ℚ) :
    0 ≤ mk ((aeval z p - aeval w p) / d) ∧
    stdPart ((aeval z p - aeval w p) / d) =
      ∑ i, aeval (stdPart ∘ z) (pderiv i p) * stdPart ((z i - w i) / d) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm, add_div]
    refine ⟨(le_min hp.1 hq.1).trans (min_le_mk_add _ _), ?_⟩
    simp only [stdPart_add hp.1 hq.1, hp.2, hq.2, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hf : 0 ≤ mk (aeval w p) := by
      let v : ι → boundedAlgebra K := fun i ↦ ⟨w i,hw i⟩
      rw [← show (boundedAlgebra K).val (aeval v p) = aeval w p from
        comp_aeval_apply v (boundedAlgebra K).val p]
      exact (aeval v p).property
    rw [map_mul, map_mul, aeval_X, aeval_X, show
        (aeval z p * z j - aeval w p * w j) / d =
        (aeval z p - aeval w p) / d * z j + aeval w p * ((z j - w j) / d) by ring]
    have h₁ : 0 ≤ mk ((aeval z p - aeval w p) / d * z j) := add_nonneg hp.1 (hz j)
    have h₂ : 0 ≤ mk (aeval w p * ((z j - w j) / d)) := add_nonneg hf (hd j)
    refine ⟨(le_min h₁ h₂).trans (min_le_mk_add _ _), ?_⟩
    rw [stdPart_add h₁ h₂, stdPart_mul hp.1 (hz j), stdPart_mul hf (hd j), hp.2,
      stdPart_aeval w hw, he]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, aeval_X,
      Function.comp_apply, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [pderiv_X_of_ne (Ne.symm hi)]
      · simp

theorem exp_lower (h : TarskiDC.ExpLaws F) (x y : K) :
    F y * (x - y) ≤ F x - F y := by
  have hx := mul_le_mul_of_nonneg_left (h.tangent (x-y)) (h.pos y).le
  rw [← h.add, add_sub_cancel] at hx
  linarith

theorem fd_exp (h : TarskiDC.ExpLaws F) {x y d : K} (hd : 0 < d)
    (hx : 0 ≤ mk (F x)) (hy : 0 ≤ mk (F y)) (he : stdPart (F y) = stdPart (F x))
    (hxy : 0 ≤ mk ((x-y)/d)) (hF : 0 ≤ mk ((F x - F y)/d)) :
    stdPart ((F x - F y)/d) = stdPart (F x) * stdPart ((x-y)/d) := by
  have h₁ : F y * ((x-y)/d) ≤ (F x - F y)/d := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (exp_lower h _ _) hd.le
  have h₂ : (F x - F y)/d ≤ F x * ((x-y)/d) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [exp_lower h y x]) hd.le
  have hl := stdPart_monotoneOn (show 0 ≤ mk (F y * ((x-y)/d)) from add_nonneg hy hxy) hF h₁
  have hu := stdPart_monotoneOn hF (show 0 ≤ mk (F x * ((x-y)/d)) from add_nonneg hx hxy) h₂
  rw [stdPart_mul hy hxy, he] at hl
  rw [stdPart_mul hx hxy] at hu
  exact le_antisymm hu hl

theorem unique_regular (h : TarskiDC.ExpLaws F) (g : Fin l → Fin n) (P : Equations n l)
    (z w : Coordinates n l → K) (hz : ∀ i, 0 ≤ mk (z i)) (hw : ∀ i, 0 ≤ mk (w i))
    (he : stdPart ∘ w = stdPart ∘ z)
    (ez : ∀ i, z (.inr i) = F (z (.inl (g i))))
    (ew : ∀ i, w (.inr i) = F (w (.inl (g i))))
    (pz : ∀ i, aeval z (P i) = 0) (pw : ∀ i, aeval w (P i) = 0)
    (hr : (expJac g P (stdPart ∘ z)).det ≠ 0) : z = w := by
  classical
  by_contra hne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |z i - w i|)
    ⟨k,Finset.mem_univ _⟩
  let d := |z j - w j|
  have hd : 0 < d := (abs_pos.mpr (sub_ne_zero.mpr hk)).trans_le (hj k (Finset.mem_univ _))
  have hf (i) : 0 ≤ mk ((z i - w i) / d) := by
    have hb : |(z i - w i) / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact hj i (Finset.mem_univ _)
    exact (le_min (show 0 ≤ mk (-1:K) by simp) (show 0 ≤ mk (1:K) by simp)).trans
      (min_le_mk_of_le_of_le (abs_le.mp hb).1 (abs_le.mp hb).2)
  let v := fun i ↦ stdPart ((z i - w i) / d)
  have hv : ∀ i, v i = 0 := by
    apply kernel_expJac g P (stdPart ∘ z) hr
    · intro i
      have hs := congrFun he (.inr i)
      have hl := hz (.inr i)
      have ht := hw (.inr i)
      have hm := hf (.inr i)
      simp only [v, smul_eq_mul, Function.comp_apply, ez, ew] at hs hl ht hm ⊢
      exact fd_exp h hd hl ht hs (hf _) hm
    · intro i
      have hh := (fd_poly z w d hz hw he hf (P i)).2
      rw [pz, pw, sub_zero, zero_div, stdPart_zero] at hh
      exact hh.symm
  have hvj := hv j
  have hn : z j - w j ≠ 0 := abs_pos.mp hd
  rcases lt_or_gt_of_ne hn with hs | hs
  · unfold v d at hvj
    rw [abs_of_neg hs, div_neg_eq_neg_div, div_self hn, stdPart_neg, stdPart_one] at hvj
    exact (by norm_num : (-1:ℝ) ≠ 0) hvj
  · simp [v, d, abs_of_pos hs, div_self hn] at hvj

#print axioms TarskiLift.unique_regular
end TarskiLift
