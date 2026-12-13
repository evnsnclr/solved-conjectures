import GapBase
import GapSlope
import GapPolynomial
import GapFinish

/-!
Closing both exceptional polynomials, including horizontal rational directions.
The statements below isolate the two precise real-logarithm estimates needed.
-/
namespace Gap364

open MvPolynomial

def GenericEstimate : Prop :=
  ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
    ∃ C : ℝ, ∀ n a b : ℕ, Near n a b →
      eval ![(n : ℚ), (a : ℚ), (b : ℚ)] P ≠ 0 →
      Real.log n ≤ 16 * Real.log b + C

def SlopeEstimate : Prop :=
  ∀ r m : ℕ, 0 < r → r < m →
    ∃ (d : ℕ) (P : MvPolynomial (Fin 2) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ n t : ℕ, Near n (r*t) (m*t) →
        eval ![(n : ℚ), (t : ℚ)] P ≠ 0 →
        Real.log n ≤ 20 * Real.log ((m*t : ℕ) : ℝ) + C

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

private lemma logb {n a b : ℕ} (h : Near n a b) : 0 ≤ Real.log b := by
  have hb := h.hb
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ b by omega)

private lemma one_direction (hs : SlopeEstimate) (q : ℚ) :
    ∃ K : ℝ, ∀ n a b : ℕ, Near n a b → (a : ℚ) / b = q →
      Real.log n ≤ K * Real.log b := by
  by_cases hq : 0 < q ∧ q < 1
  · obtain ⟨r,m,hr,hrm,par⟩ := ratio_param q hq.1 hq.2
    obtain ⟨_,P,hp,hd,C,hC⟩ := hs r m hr hrm
    obtain ⟨K₁,h₁⟩ := exceptional_two P hp hd
    obtain ⟨K₂,h₂⟩ := absorb_constant 20 C
    refine ⟨max K₁ K₂, ?_⟩
    intro n a b h hq'
    obtain ⟨t,ht,ha,hb⟩ := par a b h.ha h.hab hq'
    subst a
    subst b
    by_cases exc : eval ![(n : ℚ), (t : ℚ)] P = 0
    · have htm := Nat.le_mul_of_pos_left t (hr.trans hrm)
      exact (h₁ n t (m*t) h.hn ht htm h.hb exc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (logb h))
    · exact ((hC n t h exc).trans (h₂ _ h.hb)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (logb h))
  · refine ⟨0, ?_⟩
    intro n a b h he
    have ha := h.ha
    have hab := h.hab
    have hb : (0 : ℚ) < b := by exact_mod_cast (ha.trans hab)
    apply False.elim
    apply hq
    rw [← he]
    exact ⟨div_pos (by positivity) hb, (div_lt_one hb).mpr (by exact_mod_cast hab)⟩

/-- An exceptional direction uses its own polynomial and constant. Only
finitely many directions ever have to be combined. -/
theorem close_cases (hg : GenericEstimate) (hs : SlopeEstimate) : LogBound := by
  classical
  obtain ⟨_,P,hp,hd,C,hC⟩ := hg
  obtain ⟨K₁,s,hsfin,h₁⟩ := exceptional_three P hp hd
  obtain ⟨K₂,h₂⟩ := absorb_constant 16 C
  choose f hf using one_direction hs
  obtain ⟨K₃,h₃⟩ := (hsfin.image f).bddAbove
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro n a b h
  have hg0 : K₁ ≤ max (max K₁ K₂) K₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hg1 : K₂ ≤ max (max K₁ K₂) K₃ := (le_max_right _ _).trans (le_max_left _ _)
  by_cases exc : eval ![(n : ℚ),(a : ℚ),(b : ℚ)] P = 0
  · rcases h₁ n a b h exc with home | dir
    · exact home.trans (mul_le_mul_of_nonneg_right hg0 (logb h))
    · have hk : f ((a : ℚ) / b) ≤ K₃ := h₃ (Set.mem_image_of_mem f dir)
      exact (hf _ n a b h rfl).trans
        (mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) (logb h))
  · exact ((hC n a b h exc).trans (h₂ _ h.hb)).trans
      (mul_le_mul_of_nonneg_right hg1 (logb h))

end Gap364

#print axioms Gap364.close_cases
