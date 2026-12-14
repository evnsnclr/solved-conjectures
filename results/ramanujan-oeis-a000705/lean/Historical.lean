import RamanujanOEIS
import OEIS.Domain

/-!
A *consequence* for Ramanujan §32. The proof of the OEIS root imports
nothing from this module. The formula for Largest is the one-sided
predicate of @Dugongue, with the same positive domain as the OMA problem.
-/

namespace OEIS705
open OMA.S_oeis_a000705 OMA.R_oeis_a000705_R1

/-- Ramanujan allows a tie only with a smaller competitor. -/
def Largest (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k < n → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε) ∧
    (n < k → (k.divisors.card : ℝ) / (k : ℝ) ^ ε < (n.divisors.card : ℝ) / (n : ℝ) ^ ε)

noncomputable def score (t : ℝ) (n : ℕ) : ℝ := (n.divisors.card : ℝ) / (n : ℝ) ^ t

def Wins (t : ℝ) (n : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → score t k ≤ score t n

/-- The same two witnesses need not work. At t = 1, 1 ties with 2. -/
theorem boundary_tie : Wins 1 1 ∧ Wins 1 2 ∧ score 1 1 = score 1 2 := by
  have h1 : score 1 1 = 1 := by simp [score]
  have h2 : score 1 2 = 1 := by norm_num [score, card_two]
  refine ⟨fun k hk => ?_, fun k hk => ?_, h1.trans h2.symm⟩
  · rw [h1]
    exact score_one_bound k hk
  · rw [h2]
    exact score_one_bound k hk

/-- Sharing an exponent suffices even without an adjacency hypothesis. -/
theorem same_exponent {m n : ℕ} {t : ℝ} (ht : 0 < t)
    (hm : 1 ≤ m) (hmn : m < n) (wm : Wins t m) (wn : Wins t n) :
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  rcases OMA.oeisH1 m n hm (hm.trans hmn.le) hmn t ht wm wn with h | h
  · exact h
  · obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, hpa, hqb⟩ := h
    exact (OMA.oeisH2 p q a b hp hq hpq ha hb t ht hpa hqb).elim

theorem no_three {i m n : ℕ} {t : ℝ} (ht : 0 < t) (hi : 1 ≤ i)
    (him : i < m) (hmn : m < n) (wi : Wins t i) (wm : Wins t m) (wn : Wins t n) :
    False := by
  obtain ⟨p, hp, ep⟩ := same_exponent ht hi him wi wm
  obtain ⟨q, hq, eq⟩ := same_exponent ht (hi.trans him.le) hmn wm wn
  obtain ⟨r, hr, er⟩ := same_exponent ht hi (him.trans hmn) wi wn
  have e : r = q * p := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < i by omega)
    rw [← er, eq, ep, Nat.mul_assoc]
  exact Nat.not_prime_mul hq.ne_one hp.ne_one (e ▸ hr)

/-- Increase the exponent just enough to break all larger ties.
The finitely many smaller comparisons remain weak at the new slope. -/
private theorem increase {m : ℕ} {t : ℝ} (hm : 1 ≤ m) (ht : 0 < t)
    (wm : Wins t m) (hs : ∀ k : ℕ, 1 ≤ k → k < m → score t k < score t m) :
    Largest m := by
  classical
  let A (k : ℕ) := Real.log (k.divisors.card : ℝ)
  let B (k : ℕ) := Real.log (k : ℝ)
  let slope (k : ℕ) := (A m - A k) / (B m - B k)
  let S := insert (t + 1) ((Finset.Ico 1 m).image slope)
  have Sne : S.Nonempty := ⟨t + 1, Finset.mem_insert_self _ _⟩
  let s := S.min' Sne
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : B i < B j :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have ts : t < s := by
    have h : s ∈ S := S.min'_mem Sne
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; linarith
    · obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp h
      obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
      have hlt : A k - t * B k < A m - t * B m := by
        exact lt_of_not_ge fun hge =>
          (hs k hk1 hkm).not_ge ((log_score_le_iff hm hk1 t).mp hge)
      rw [← eq]
      exact (lt_div_iff₀ (sub_pos.mpr (hB k m hk1 hkm))).mpr (by linarith)
  refine ⟨hm, s, ht.trans ts, fun k hk => ⟨?_, ?_⟩⟩
  · intro hkm
    have hle : s ≤ slope k := Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem slope (Finset.mem_Ico.mpr ⟨hk, hkm⟩)))
    have hh := (le_div_iff₀ (sub_pos.mpr (hB k m hk hkm))).mp hle
    apply (log_score_le_iff hk hm s).mp
    change A k - s * B k ≤ A m - s * B m
    linarith
  · intro hmk
    have hh : A k - t * B k ≤ A m - t * B m := (log_score_le_iff hk hm t).mpr (wm k hk)
    apply lt_of_not_ge
    intro hle
    have h' : A m - s * B m ≤ A k - s * B k := (log_score_le_iff hm hk s).mpr hle
    nlinarith [mul_pos (sub_pos.mpr ts) (sub_pos.mpr (hB m k hm hmk))]

/-- Set-level correspondence proved after H2. Exponents may change. -/
theorem all_iff_largest (m : ℕ) : IsSHC m ↔ Largest m := by
  constructor
  · rintro ⟨hm, t, ht, h⟩
    have wm : Wins t m := h
    by_cases hgt : ∀ n : ℕ, m < n → score t n < score t m
    · exact ⟨hm, t, ht, fun n hn => ⟨fun _ => wm n hn, hgt n⟩⟩
    · push Not at hgt
      obtain ⟨n, hmn, hn⟩ := hgt
      have wn : Wins t n := fun i hi => (wm i hi).trans hn
      apply increase hm ht wm
      intro i hi him
      exact lt_of_not_ge fun hge =>
        no_three ht hi him hmn (fun k hk => (wm k hk).trans hge) wm wn
  · rintro ⟨hm, t, ht, h⟩
    refine ⟨hm, t, ht, fun i hi => ?_⟩
    rcases lt_trichotomy i m with hlt | rfl | hgt
    · exact (h i hi).1 hlt
    · exact le_rfl
    · exact ((h i hi).2 hgt).le

end OEIS705
