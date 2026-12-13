import GapBase

/-!
Separate a known slope in log coordinates from an unspecified additive
constant. The exponent below applies beyond an unspecified threshold.
-/
namespace Gap364.Degree

noncomputable def slope (d : ℕ) : ℝ := max 20 (d : ℝ)
noncomputable def power (d : ℕ) : ℝ := (slope d + 1)⁻¹

def Affine (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ n a b : ℕ, Near n a b → Real.log n ≤ slope d * Real.log b + C

def EventuallyAt (d : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n a b : ℕ, N ≤ n → 0 < a → a < b →
    n.Powerful → (n+a).Powerful → (n+b).Powerful →
    (n : ℝ) ^ power d < (b : ℝ)

theorem power_pos (d : ℕ) : 0 < power d := by
  have hd : 20 ≤ slope d := le_max_left _ _
  exact inv_pos.mpr (by linarith only [hd])

theorem affine_eventual {d : ℕ} (h : Affine d) : EventuallyAt d := by
  obtain ⟨C,hC⟩ := h
  have h20 : 20 ≤ slope d := le_max_left _ _
  have h0 : 0 ≤ slope d := by linarith only [h20]
  have hp : 0 < slope d + 1 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp ((slope d + 1)*C))
  refine ⟨N,?_⟩
  intro n a b hNn ha hab hn hy hz
  have hlarge : Real.exp ((slope d + 1)*C) < n :=
    hN.trans_le (by exact_mod_cast hNn)
  have hnp : (0:ℝ) < n := (Real.exp_pos _).trans hlarge
  have hbp : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbp0 : (0:ℝ) < b := zero_lt_one.trans hbp
  have ht := (Real.lt_log_iff_exp_lt hnp).mpr hlarge
  unfold power
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hnp _) hbp0, Real.log_rpow hnp,
    inv_mul_lt_iff₀ hp]
  by_cases hbn : b ≤ n
  · have hu := hC n a b ⟨ha,hab,hbn,hn,hy,hz⟩
    by_contra! bad
    have hl : Real.log b ≤ C := by linarith only [hu,bad]
    have hl' := mul_le_mul_of_nonneg_left hl h0
    linarith only [ht,hu,hl']
  · have hnb : (n : ℝ) < b := by exact_mod_cast lt_of_not_ge hbn
    have hl := Real.log_lt_log hnp hnb
    have hterm := mul_nonneg h0 (Real.log_pos hbp).le
    linarith only [hl,hterm]

end Gap364.Degree
#print axioms Gap364.Degree.affine_eventual
