import GapFinish

/-!
# Statement checks for Erdős #364

These lemmas are independent of the analytic argument. They connect:
* the exact Lean index statement, with 0 included among powerful naturals,
* the index statement restricted to positive powerful numbers,
* an eventual bound allowing a positive multiplier and finitely many exceptions, and
* one uniform logarithmic bound on the subset of ordered triples with span
  at most their starting value.
-/

namespace Gap364

def Strong : Prop :=
  ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Nat.Powerful (k+2) - Nat.nth Nat.Powerful k >
      (Nat.nth Nat.Powerful k : ℝ) ^ c

def PositivePowerful (n : ℕ) : Prop := 0 < n ∧ n.Powerful

def PositiveStrong : Prop :=
  ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth PositivePowerful (k+2) - Nat.nth PositivePowerful k >
      (Nat.nth PositivePowerful k : ℝ) ^ c

private theorem zero_powerful : Nat.Powerful 0 := by
  intro p _
  exact dvd_zero _

open scoped Classical in
private theorem count_shift :
    ∀ n : ℕ, 0 < n →
      Nat.count Nat.Powerful n =
      Nat.count PositivePowerful n + 1 := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero =>
    have h0 : ¬PositivePowerful 0 := by simp [PositivePowerful]
    simp [Nat.count_one, zero_powerful, h0]
  | succ m ih =>
    rw [Nat.count_succ Nat.Powerful (m+1), Nat.count_succ PositivePowerful (m+1), ih]
    by_cases hp : Nat.Powerful (m+1)
    · have hpos : PositivePowerful (m+1) := ⟨Nat.succ_pos m, hp⟩
      rw [ite_eq_left hp, ite_eq_left hpos]
    · have hpos : ¬PositivePowerful (m+1) := fun h => hp h.2
      rw [ite_eq_right hp, ite_eq_right hpos]

/-- The positive sequence in zero-based indexing is shifted by exactly one. -/
theorem nth_positive (k : ℕ) :
    Nat.nth PositivePowerful k = Nat.nth Nat.Powerful (k+1) := by
  classical
  let v := Nat.nth Nat.Powerful (k+1)
  have hv : 0 < v := (Nat.zero_le _).trans_lt
    (Nat.nth_strictMono powerful_infinite (Nat.succ_pos k))
  have hp : PositivePowerful v := ⟨hv, Nat.nth_mem_of_infinite powerful_infinite _⟩
  have hcnt : Nat.count PositivePowerful v = k := by
    have e := count_shift v hv
    have ek : Nat.count Nat.Powerful v = k+1 := Nat.count_nth_of_infinite powerful_infinite _
    omega
  calc
    Nat.nth PositivePowerful k = Nat.nth PositivePowerful (Nat.count PositivePowerful v) :=
      congrArg _ hcnt.symm
    _ = v := Nat.nth_count hp

theorem strong_iff_positive : Strong ↔ PositiveStrong := by
  constructor
  · rintro ⟨c, hc, hg⟩
    refine ⟨c, hc, ?_⟩
    intro k
    rw [nth_positive, nth_positive]
    exact hg (k+1)
  · rintro ⟨c, hc, hg⟩
    refine ⟨c, hc, ?_⟩
    intro k
    cases k with
    | zero =>
      have hz := Nat.nth_zero_of_zero zero_powerful
      have ht := Nat.nth_strictMono powerful_infinite (show 0 < 0 + 2 by decide)
      rw [hz] at ht
      have ht' : (0 : ℝ) < (Nat.nth Nat.Powerful (0+2) : ℝ) := by exact_mod_cast ht
      simpa only [hz, Nat.cast_zero, Real.zero_rpow hc.ne', Nat.sub_zero, sub_zero] using ht'
    | succ k =>
      have e := hg k
      rw [nth_positive, nth_positive] at e
      exact e

/-- A weaker-looking formulation allowing arbitrary fixed positive multiplier
    and threshold, with a non-strict inequality. -/
def Eventual : Prop :=
  ∃ (c A : ℝ) (T : ℕ), 0 < c ∧ 0 < A ∧ ∀ k : ℕ, T ≤ k →
    A * (Nat.nth Nat.Powerful k : ℝ) ^ c ≤
      (Nat.nth Nat.Powerful (k+2) : ℝ) - (Nat.nth Nat.Powerful k : ℝ)

private theorem span_rank {n a b : ℕ} (h : Near n a b) :
    ∃ k : ℕ, Nat.nth Nat.Powerful k = n ∧
      (Nat.nth Nat.Powerful (k+2) : ℝ) - (n : ℝ) ≤ (b : ℝ) := by
  classical
  have hi : Nat.count Nat.Powerful n < Nat.count Nat.Powerful (n+a) :=
    Nat.count_strict_mono h.p0 (by have := h.ha; omega)
  have hj : Nat.count Nat.Powerful (n+a) < Nat.count Nat.Powerful (n+b) :=
    Nat.count_strict_mono h.p1 (by have := h.hab; omega)
  let k := Nat.count Nat.Powerful n
  have hidx : k+2 ≤ Nat.count Nat.Powerful (n+b) := by omega
  have ht : Nat.nth Nat.Powerful (k+2) ≤ n+b := by
    have ht' := Nat.nth_monotone powerful_infinite hidx
    rwa [Nat.nth_count h.p2] at ht'
  refine ⟨k, Nat.nth_count h.p0, ?_⟩
  have ht' : (Nat.nth Nat.Powerful (k+2) : ℝ) ≤ (n : ℝ) + (b : ℝ) := by
    exact_mod_cast ht
  linarith

private theorem absorb {D : ℝ} (hD : 0 ≤ D) {b : ℕ} (hb : 2 ≤ b) :
    D ≤ D / Real.log 2 * Real.log b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hblog : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  calc
    D = D / Real.log 2 * Real.log 2 := (div_mul_cancel₀ D h2.ne').symm
    _ ≤ D / Real.log 2 * Real.log b :=
      mul_le_mul_of_nonneg_left hblog (div_nonneg hD h2.le)

theorem strong_to_eventual (hs : Strong) : Eventual := by
  obtain ⟨c, hc, hgap⟩ := hs
  refine ⟨c, 1, 0, hc, zero_lt_one, ?_⟩
  intro k _
  have hle := Nat.nth_monotone powerful_infinite (Nat.le_add_right k 2)
  have hlt : (Nat.nth Nat.Powerful k : ℝ) ^ c <
      (Nat.nth Nat.Powerful (k+2) : ℝ) - (Nat.nth Nat.Powerful k : ℝ) := by
    simpa only [Nat.cast_sub hle] using hgap k
  rw [one_mul]
  exact hlt.le

theorem eventual_to_logBound (he : Eventual) : LogBound := by
  obtain ⟨c, A, T, hc, hA, hgap⟩ := he
  let N := Nat.nth Nat.Powerful T
  let K := Real.log N / Real.log 2
  let L := c⁻¹ * (1 + |Real.log A| / Real.log 2)
  refine ⟨max K L, ?_⟩
  intro n a b h
  obtain ⟨k, hk, hspan⟩ := span_rank h
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hblog := Real.log_natCast_nonneg b
  by_cases hT : T ≤ k
  · have hsmall := hgap k hT
    rw [hk] at hsmall
    have hlog := Real.log_le_log (mul_pos hA (Real.rpow_pos_of_pos hn c)) (hsmall.trans hspan)
    rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hn c).ne', Real.log_rpow hn] at hlog
    have ha := absorb (abs_nonneg (Real.log A)) h.hb
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K L) hblog)
    unfold L
    rw [mul_assoc, le_inv_mul_iff₀ hc, add_mul, one_mul]
    linarith [neg_le_abs (Real.log A)]
  · have hle : n ≤ N := hk.symm.le.trans
      (Nat.nth_monotone powerful_infinite (lt_of_not_ge hT).le)
    have hearly := Real.log_le_log hn (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hle)
    exact (hearly.trans (absorb (Real.log_natCast_nonneg N) h.hb)).trans
      (mul_le_mul_of_nonneg_right (le_max_left K L) hblog)

/-- The restricted logarithmic input has precisely the strength of the goal. -/
theorem logBound_iff_strong : LogBound ↔ Strong :=
  ⟨finish, fun hs => eventual_to_logBound (strong_to_eventual hs)⟩

theorem strong_iff_eventual : Strong ↔ Eventual :=
  ⟨strong_to_eventual, fun he => finish (eventual_to_logBound he)⟩

end Gap364
