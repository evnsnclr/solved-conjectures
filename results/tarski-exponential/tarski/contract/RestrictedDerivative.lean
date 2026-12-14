import RestrictedTheory

/-!
# The derivative identity over an arbitrary ordered field

The algebraic axioms imply the derivative condition of Berarducci–Gallinaro
Definition 4.8. We also prove the full analogue in Remark 4.6. The estimate
uses the normalization of Real.HasDerivAtM in Formal Papers' OrderedFieldCalculus.
-/

namespace TarskiDC

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {F : K → K}

/-- At zero, the two tangent inequalities give a quadratic remainder bound. -/
theorem RExpLaws.quadratic_error (h : RExpLaws F) (t : K) (ht : |t| < 1/2) :
    0 ≤ F t - 1 - t ∧ F t - 1 - t ≤ 2 * t ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have ht' : -1 < t ∧ t < 1 := by constructor <;> linarith
  have hn : -1 < -t ∧ -t < 1 := by constructor <;> linarith
  have hp : 0 ≤ F t - 1 - t := by linarith only [h.tangent t ht']
  have hm := mul_le_mul_of_nonneg_right (h.tangent (-t) hn) (h.pos t ht').le
  rw [← h.add (-t) t hn ht' (by simp), neg_add_cancel, h.zero] at hm
  have hc := mul_le_mul_of_nonneg_left (show (1:K)/2 ≤ 1 + -t by linarith) hp
  exact ⟨hp, by nlinarith only [hm, hc]⟩

private theorem derivative_of_local_add (x r : K) (hx : 0 < F x) (hr : 0 < r)
    (ha : ∀ t, |t| < r → F (x+t) = F x * F t)
    (hq : ∀ t, |t| < 1/2 → 0 ≤ F t - 1 - t ∧ F t - 1 - t ≤ 2 * t ^ 2) :
    ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ y : K, |y-x| < δ → |F y - F x - F x * (y-x)| ≤ ε * |y-x| := by
  intro ε hε
  refine ⟨min r (min (1/2) (ε / (2 * F x))),
    lt_min hr (lt_min (by positivity) (by positivity)), ?_⟩
  intro y hy
  obtain ⟨hyr, hy'⟩ := lt_min_iff.mp hy
  obtain ⟨hyh, hye⟩ := lt_min_iff.mp hy'
  obtain ⟨hl, hu⟩ := hq (y-x) hyh
  have he := ha (y-x) hyr
  rw [show x + (y-x) = y by ring] at he
  have ht : F y - F x - F x * (y-x) = F x * (F (y-x) - 1 - (y-x)) := by
    rw [he]
    ring
  rw [ht, abs_mul, abs_of_pos hx, abs_of_nonneg hl]
  calc
    _ ≤ F x * (2 * (y-x) ^ 2) := mul_le_mul_of_nonneg_left hu hx.le
    _ = (|y-x| * (2 * F x)) * |y-x| := by rw [← sq_abs]; ring
    _ ≤ ε * |y-x| :=
      mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity : 0 < 2 * F x)).mp hye).le
        (abs_nonneg _)

/-- The derivative of the restricted exponential at every interior point is its value. -/
theorem RExpLaws.derivative (h : RExpLaws F) (x : K) (hx : -1 < x ∧ x < 1) :
    ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ y : K, |y-x| < δ → |F y - F x - F x * (y-x)| ≤ ε * |y-x| := by
  refine derivative_of_local_add x (min 1 (min (1+x) (1-x))) (h.pos x hx)
    (lt_min one_pos (lt_min (by linarith [hx.1]) (by linarith [hx.2]))) ?_ h.quadratic_error
  intro t ht
  obtain ⟨ht1, ht'⟩ := lt_min_iff.mp ht
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht'
  exact h.add x t hx (abs_lt.mp ht1)
    ⟨by linarith only [(abs_lt.mp h₁).1], by linarith only [(abs_lt.mp h₂).2]⟩

/-- For the full exponential the addition law holds globally. At zero one
can use the same estimate on a small enough interval. -/
theorem ExpLaws.derivative (h : ExpLaws F) (x : K) :
    ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ y : K, |y-x| < δ → |F y - F x - F x * (y-x)| ≤ ε * |y-x| := by
  refine derivative_of_local_add x 1 (h.pos x) one_pos (fun t _ => h.add x t) ?_
  intro t ht
  have ht' : -1 < t ∧ t < 1 := abs_lt.mp (ht.trans (by norm_num))
  simpa only [if_pos ht'] using h.restrict.quadratic_error t ht

#print axioms RExpLaws.derivative
#print axioms ExpLaws.derivative

end TarskiDC
