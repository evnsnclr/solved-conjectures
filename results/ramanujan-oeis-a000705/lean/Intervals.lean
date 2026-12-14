import OEISAll

/-!
Endpoint checks for the all-positive-integer convention. In the notation of
J.-L. Nicolas's manuscript (3.5), the initial crossing is ε₂ = 1.
The strict comparison to larger numbers removes the lower endpoint only.
All of these statements are consequences of the all-maximizers proof.
-/

namespace OEIS705
open OMA.S_oeis_a000705 OMA.R_oeis_a000705_R1

noncomputable def cut (x y : ℕ) : ℝ :=
  (Real.log (y.divisors.card : ℝ) - Real.log (x.divisors.card : ℝ)) /
  (Real.log (y : ℝ) - Real.log (x : ℝ))

noncomputable def crossing (i : ℕ) := cut (productAt i) (productAt (i + 1))

private lemma order {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (t : ℝ) :
    (score t x ≤ score t y ↔ t ≤ cut x y) ∧
    (score t y ≤ score t x ↔ cut x y ≤ t) := by
  have h : 0 < Real.log (y : ℝ) - Real.log (x : ℝ) := sub_pos.mpr
    (Real.log_lt_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxy))
  have hy := hx.trans hxy.le
  unfold cut score
  rw [← log_score_le_iff hx hy t, ← log_score_le_iff hy hx t,
    le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> constructor <;> intro he <;> linarith

private lemma neighbors (i : ℕ) :
    IsSHC (productAt i) ∧ IsSHC (productAt (i + 1)) ∧ productAt i < productAt (i + 1) ∧
    ∀ k, productAt i < k → k < productAt (i + 1) → ¬ IsSHC k := by
  cases i with
  | zero =>
    rw [first_product, productAt]
    exact ⟨one_isSHC, two_isSHC, by decide, fun k h1 h2 => by omega⟩
  | succ i =>
    have h1 := Nat.nth_mem_of_infinite infinite i
    have h2 := Nat.nth_mem_of_infinite infinite (i + 1)
    refine ⟨((member_iff _).mp h1).2, ((member_iff _).mp h2).2,
      Nat.nth_strictMono infinite (Nat.lt_succ_self i), ?_⟩
    intro k hk hlt hs
    have hk' := (member_iff k).mpr ⟨h1.1.trans hk, hs⟩
    exact hlt.not_ge ((Nat.nth_add_one_le_iff infinite hk').mpr hk)

theorem crossing_wins (i : ℕ) :
    0 < crossing i ∧ Wins (crossing i) (productAt i) ∧ Wins (crossing i) (productAt (i + 1)) := by
  obtain ⟨hx, hy, hxy, hn⟩ := neighbors i
  obtain ⟨t, ht, wx, wy⟩ := shc_common_exponent _ _ hx hy hxy hn
  have ho := order hx.1 hxy t
  have ht' : t = crossing i :=
    le_antisymm (ho.1.mp (wy _ hx.1)) (ho.2.mp (wx _ hy.1))
  rw [← ht']
  exact ⟨ht, wx, wy⟩

/-- The correct intervals for every positive-index product, including 2.
The first line allows every tie. The second keeps only the largest maximizer.
The third requires a unique maximizer. -/
theorem parameter_windows (i : ℕ) :
    0 < crossing (i + 1) ∧ crossing (i + 1) < crossing i ∧
    ∀ t : ℝ, (Wins t (productAt (i + 1)) ↔ crossing (i + 1) ≤ t ∧ t ≤ crossing i) ∧
      ((Wins t (productAt (i + 1)) ∧
        ∀ k, productAt (i + 1) < k → score t k < score t (productAt (i + 1))) ↔
          crossing (i + 1) < t ∧ t ≤ crossing i) ∧
      ((Wins t (productAt (i + 1)) ∧
        ∀ k, 1 ≤ k → k ≠ productAt (i + 1) → score t k < score t (productAt (i + 1))) ↔
          crossing (i + 1) < t ∧ t < crossing i) := by
  obtain ⟨ha, hb, hab, _⟩ := neighbors i
  obtain ⟨_, hc, hbc, _⟩ := neighbors (i + 1)
  obtain ⟨hhi, wa, wb⟩ := crossing_wins i
  obtain ⟨hlo, wb', wc⟩ := crossing_wins (i + 1)
  have hlh : crossing (i + 1) < crossing i := by
    have hle : crossing (i + 1) ≤ crossing i :=
      (order ha.1 hab _).1.mp (wb' _ ha.1)
    refine lt_of_le_of_ne hle fun eq => ?_
    rw [eq] at wc
    exact no_three hhi ha.1 hab hbc wa wb wc
  refine ⟨hlo, hlh, fun t => ?_⟩
  have win : Wins t (productAt (i + 1)) ↔ crossing (i + 1) ≤ t ∧ t ≤ crossing i := by
    constructor
    · intro w
      exact ⟨(order hb.1 hbc _).2.mp (w _ hc.1), (order ha.1 hab _).1.mp (w _ ha.1)⟩
    · rintro ⟨lo, hi⟩ k hk
      rcases lt_trichotomy k (productAt (i + 1)) with small | rfl | large
      · exact (order hk small t).1.mpr (hi.trans ((order hk small _).1.mp (wb _ hk)))
      · exact le_rfl
      · exact (order hb.1 large t).2.mpr (((order hb.1 large _).2.mp (wb' _ hk)).trans lo)
  have big (lo : crossing (i + 1) < t) (k : ℕ) (hk : productAt (i + 1) < k) :
      score t k < score t (productAt (i + 1)) := by
    apply lt_of_not_ge
    intro h
    exact lo.not_ge (((order hb.1 hk t).1.mp h).trans
      ((order hb.1 hk _).2.mp (wb' _ (hb.1.trans hk.le))))
  have little (hi : t < crossing i) (k : ℕ) (hk : 1 ≤ k) (hlt : k < productAt (i + 1)) :
      score t k < score t (productAt (i + 1)) := by
    apply lt_of_not_ge
    intro h
    exact hi.not_ge (((order hk hlt _).1.mp (wb _ hk)).trans ((order hk hlt t).2.mp h))
  refine ⟨win, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, h⟩
    exact ⟨lt_of_not_ge fun he => (h _ hbc).not_ge ((order hb.1 hbc t).1.mpr he), (win.mp w).2⟩
  · rintro ⟨lo, hi⟩
    exact ⟨win.mpr ⟨lo.le, hi⟩, big lo⟩
  · rintro ⟨_, h⟩
    exact ⟨lt_of_not_ge fun he => (h _ hc.1 hbc.ne').not_ge ((order hb.1 hbc t).1.mpr he),
      lt_of_not_ge fun he => (h _ ha.1 hab.ne).not_ge ((order ha.1 hab t).2.mpr he)⟩
  · rintro ⟨lo, hi⟩
    refine ⟨win.mpr ⟨lo.le, hi.le⟩, fun k hk hne => ?_⟩
    exact (lt_or_gt_of_ne hne).elim (little hi k hk) (big lo k)

/-- At exponent two, the integer 1 already scores strictly more than 2. -/
theorem first_window_check : crossing 0 = 1 ∧ ¬ Wins 2 2 := by
  constructor
  · unfold crossing
    rw [first_product, productAt]
    have h := order (x := 1) (y := 2) (by decide) (by decide) 1
    exact le_antisymm (h.2.mp boundary_tie.2.2.ge) (h.1.mp boundary_tie.2.2.le)
  · intro h
    have bad := h 1 le_rfl
    norm_num [score, card_two, Real.rpow_two] at bad

end OEIS705
