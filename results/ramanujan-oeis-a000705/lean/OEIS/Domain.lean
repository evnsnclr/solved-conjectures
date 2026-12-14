import OEIS.Definition

/-!
OEIS A002201, revision 74, restricts *both* the candidates and the
competitors to integers greater than one. All ties are retained.
The pinned OMA problem includes one in both places.
-/

namespace OEIS705

open OMA.S_oeis_a000705

/-- Membership in the sequence A002201 as defined in the OEIS entry. -/
def Member (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

lemma card_two : (2 : ℕ).divisors.card = 2 := by
  norm_num [Nat.prime_two.divisors]

lemma score_one_bound (k : ℕ) (hk : 1 ≤ k) :
    (k.divisors.card : ℝ) / (k : ℝ) ^ (1 : ℝ) ≤ 1 := by
  rw [Real.rpow_one, div_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < k),
    one_mul]
  exact_mod_cast Nat.card_divisors_le_self k

theorem one_isSHC : IsSHC 1 := by
  refine ⟨le_rfl, 1, zero_lt_one, fun k hk => ?_⟩
  simpa using score_one_bound k hk

theorem two_isSHC : IsSHC 2 := by
  refine ⟨by decide, 1, zero_lt_one, fun k hk => ?_⟩
  rw [card_two, Real.rpow_one ((2 : ℕ) : ℝ), div_self (by norm_num)]
  exact score_one_bound k hk

/-- At ε > 1, no k > 2 can do as well as 2 even when 1 is excluded. -/
lemma above_one {k : ℕ} (hk : 2 < k) {ε : ℝ} (hε : 1 < ε) :
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε <
      ((2 : ℕ).divisors.card : ℝ) / ((2 : ℕ) : ℝ) ^ ε := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  rw [card_two, Nat.cast_ofNat]
  calc
    _ ≤ (k : ℝ) / (k : ℝ) ^ ε := div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.card_divisors_le_self k) (Real.rpow_pos_of_pos hk0 ε).le
    _ = (k : ℝ) ^ ((1 : ℝ) - ε) := by rw [Real.rpow_sub hk0, Real.rpow_one]
    _ < (2 : ℝ) ^ ((1 : ℝ) - ε) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) hk' (sub_neg.mpr hε)
    _ = (2 : ℝ) / (2 : ℝ) ^ ε := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

/-- The two sets agree above one. A witness for 2 may have to change. -/
theorem member_iff (n : ℕ) : Member n ↔ 1 < n ∧ IsSHC n := by
  constructor
  · rintro ⟨hn, ε, hε, he⟩
    refine ⟨hn, ?_⟩
    rcases lt_or_eq_of_le (show 2 ≤ n by omega) with h2n | h2n
    · have he1 : ε ≤ 1 := le_of_not_gt fun h => (above_one h2n h).not_ge (he 2 (by decide))
      refine ⟨hn.le, ε, hε, fun k hk => ?_⟩
      rcases eq_or_lt_of_le hk with heq | hlt
      · subst k
        refine le_trans ?_ (he 2 (by decide))
        rw [card_two, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow,
          div_one, Nat.cast_ofNat, le_div_iff₀ (by positivity), one_mul]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he1).trans_eq
          (Real.rpow_one _)
      · exact he k hlt
    · exact h2n ▸ two_isSHC
  · rintro ⟨hn, _, ε, hε, hm⟩
    exact ⟨hn, ε, hε, fun k hk => hm k hk.le⟩

theorem two_member : Member 2 :=
  (member_iff 2).2 ⟨by decide, two_isSHC⟩

end OEIS705
