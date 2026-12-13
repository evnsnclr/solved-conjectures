import MovingPolynomial
import GapSlope
import MovingBase

/-!
Closing the exceptional sets for all positive shifts in the ordered range.
The bound on the exceptional branches only uses nonnegativity of the
prime-factor count and of the logarithm of a natural number.
-/
namespace Gap364.Moving

open MvPolynomial

private lemma excess_le_twice (m n a b : ℕ) :
    excess m n a b ≤ 2 * Real.log n := by
  have hc : 0 ≤ Quartic.count (n*(n+a)*(n+b)) := by
    unfold Quartic.count
    exact Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  unfold excess
  exact (sub_le_self _ hc).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Real.log_natCast_nonneg n))

private lemma exceptional_bound {m n a b : ℕ} {K : ℝ}
    (hl : Real.log n ≤ K * Real.log b) :
    excess m n a b ≤ 2 * K * Real.log b := by
  rw [mul_assoc]
  exact (excess_le_twice m n a b).trans (mul_le_mul_of_nonneg_left hl (by norm_num))

private lemma absorb_constant (A C : ℝ) :
    ∃ K : ℝ, ∀ b : ℕ, 2 ≤ b → A * Real.log b + C ≤ K * Real.log b := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + |C| / Real.log 2, ?_⟩
  intro b hb
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ b by exact_mod_cast hb))
    (div_nonneg (abs_nonneg C) ht.le)
  rw [div_mul_cancel₀ _ ht.ne'] at h
  rw [add_mul]
  linarith only [le_abs_self C, h]

private lemma one_direction {m : ℕ} (hs : Slopes m) (q : ℚ) :
    ∃ K : ℝ, ∀ n a b : ℕ, SmallGap n a b → (a : ℚ) / b = q →
      excess m n a b ≤ K * Real.log b := by
  by_cases hq : 0 < q ∧ q < 1
  · obtain ⟨r,s,hr,hrs,par⟩ := ratio_param q hq.1 hq.2
    obtain ⟨_,P,hp,hd,C,hC⟩ := hs r s hr hrs
    obtain ⟨K₁,h₁⟩ := exceptional_two P hp hd
    obtain ⟨K₂,h₂⟩ := absorb_constant 6 C
    refine ⟨max (2 * K₁) K₂, ?_⟩
    intro n a b h hq'
    obtain ⟨t,ht,ha,hb⟩ := par a b h.ha h.hab hq'
    subst a
    subst b
    by_cases exc : eval ![(n : ℚ), (t : ℚ)] P = 0
    · have hts := Nat.le_mul_of_pos_left t (hr.trans hrs)
      exact (exceptional_bound (h₁ n t (s*t) h.hn ht hts h.hb exc)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
    · exact ((hC n t h exc).trans (h₂ _ h.hb)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_natCast_nonneg _))
  · refine ⟨0, ?_⟩
    intro n a b h he
    have ha := h.ha
    have hab := h.hab
    have hb : (0 : ℚ) < b := by exact_mod_cast (ha.trans hab)
    apply False.elim
    apply hq
    rw [← he]
    exact ⟨div_pos (by positivity) hb, (div_lt_one hb).mpr (by exact_mod_cast hab)⟩

/-- Use the finitely many exceptional directions of the generic polynomial.
Each can have its own binary polynomial and constant. -/
theorem close_cases {m : ℕ} (hg : Generic m) (hs : Slopes m) : AllShifts m := by
  classical
  obtain ⟨_,P,hp,hd,C,hC⟩ := hg
  obtain ⟨K₁,s,hsfin,h₁⟩ := exceptional_three P hp hd
  obtain ⟨K₂,h₂⟩ := absorb_constant 5 C
  choose f hf using one_direction hs
  obtain ⟨K₃,h₃⟩ := (hsfin.image f).bddAbove
  refine ⟨max (max (2 * K₁) K₂) K₃, ?_⟩
  intro n a b h
  have hg0 : 2 * K₁ ≤ max (max (2 * K₁) K₂) K₃ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hg1 : K₂ ≤ max (max (2 * K₁) K₂) K₃ :=
    (le_max_right _ _).trans (le_max_left _ _)
  by_cases exc : eval ![(n : ℚ),(a : ℚ),(b : ℚ)] P = 0
  · rcases h₁ n a b h exc with home | dir
    · exact (exceptional_bound home).trans
        (mul_le_mul_of_nonneg_right hg0 (Real.log_natCast_nonneg b))
    · have hk : f ((a : ℚ) / b) ≤ K₃ := h₃ (Set.mem_image_of_mem f dir)
      exact (hf _ n a b h rfl).trans
        (mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) (Real.log_natCast_nonneg b))
  · exact ((hC n a b h exc).trans (h₂ _ h.hb)).trans
      (mul_le_mul_of_nonneg_right hg1 (Real.log_natCast_nonneg b))

end Gap364.Moving

#print axioms Gap364.Moving.close_cases
