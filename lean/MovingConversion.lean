import MovingBase

/-!
Extend the short-interval bound to any size of shifts. The coefficient
norm at least b pays for long intervals. No cutoff for n is needed.
-/
namespace Gap364.Moving
open Gap364.Quartic

private theorem near_parameter (η : ℝ) (hη : 0 < η) :
    ∃ m : ℕ, 0 < m ∧ 1/(m : ℝ) ≤ η := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hp := lt_trans (by positivity : (0:ℝ) < 1/η) hm
  refine ⟨m, by exact_mod_cast hp, ?_⟩
  rw [div_le_iff₀ hp, mul_comm]
  exact ((div_lt_iff₀ hη).mp hm).le

theorem all_shifts_to_moving (h : ∀ m : ℕ, 0 < m → AllShifts m) :
    MovingQuartic := by
  intro η hη
  obtain ⟨m, hm, hmη⟩ := near_parameter η hη
  obtain ⟨K,hK⟩ := h m hm
  let C := max 2 K
  have h2 : 2 ≤ C := le_max_left _ _
  have hp : 0 ≤ C := by linarith only [h2]
  refine ⟨C,hp,?_⟩
  intro n a b hn ha hab
  have hb := ha.trans hab
  have hs : b ≤ size a b := (Nat.le_add_left b a).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have ht : C * Real.log b ≤ C * (1 + Real.log (size a b)) := by
    refine mul_le_mul_of_nonneg_left ?_ hp
    exact (Real.log_le_log (by positivity) (show (b:ℝ) ≤ size a b by exact_mod_cast hs)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hlog := Real.log_natCast_nonneg n
  by_cases hbn : b ≤ n
  · have hex := hK n a b ⟨ha,hab,hbn⟩
    unfold excess at hex
    have hchange := mul_le_mul_of_nonneg_right (sub_le_sub_left hmη 2) hlog
    have hmajor := mul_le_mul_of_nonneg_right (show K ≤ C from le_max_right _ _)
      (Real.log_natCast_nonneg b)
    linarith only [hchange, hex, hmajor, ht]
  · have hl := Real.log_le_log (by positivity : (0 : ℝ) < n)
      (show (n:ℝ) ≤ b by exact_mod_cast le_of_not_ge hbn)
    have hrad : 0 ≤ count (n*(n+a)*(n+b)) :=
      Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    have hchange := mul_le_mul_of_nonneg_right (sub_le_self (2:ℝ) hη.le) hlog
    have hc := mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg b)
    linarith only [hl, hrad, hchange, hc, ht]

theorem to_input (h : MovingQuartic) : Input := by
  have inst := h (1 / 4) (by norm_num)
  rw [show (2:ℝ)-1/4=7/4 by norm_num] at inst
  exact inst

end Gap364.Moving
#print axioms Gap364.Moving.all_shifts_to_moving
#print axioms Gap364.Moving.to_input
