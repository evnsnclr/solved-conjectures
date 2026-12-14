import Intervals

/-!
A000705 in decreasing threshold order. The argument is downstream of the
proved ratio theorem, so it is independent of how one enumerates a finite table.
The factorization argument uses @DPS0340's local decomposition from H1.
The selection at a prescribed threshold uses the construction of @julianibarz.
-/

namespace OEIS705
open Finset

/-- Number of previous occurrences of p at the step from product i to product (i+1). -/
noncomputable def visits (p i : ℕ) := ((range i).filter fun j => factor (j + 1) = p).card

private lemma visits_step (p i : ℕ) :
    visits p (i + 1) = visits p i + if factor (i + 1) = p then 1 else 0 := by
  unfold visits
  rw [range_add_one, filter_insert]
  split <;> simp

theorem valuation_visits (p i : ℕ) : (productAt i).factorization p = visits p i := by
  induction i with
  | zero => simp [productAt, visits]
  | succ i ih =>
    obtain ⟨hq, he⟩ := factor_step i
    rw [he, Nat.factorization_mul hq.ne_zero (product_pos i).ne', Finsupp.add_apply,
      hq.factorization, ih, visits_step]
    by_cases eq : factor (i + 1) = p
    · simp [eq, add_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm eq), ite_eq_right eq, add_zero, zero_add]

/-- At a tied prime step, its threshold index is exactly one more than
the old valuation. Both directions of the score comparison are used. -/
private lemma tied_step {x p : ℕ} (hx : 1 ≤ x) (hp : p.Prime) {t : ℝ}
    (he : score t x = score t (p * x)) :
    (p : ℝ) ^ t = (((x.factorization p + 1 : ℕ) : ℝ) + 1) / ((x.factorization p + 1 : ℕ) : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  let e := x.factorization p
  let y := x / p ^ e
  have hxy : p ^ e * y = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hxy
    exact hx0 hxy.symm
  have hcop : Nat.Coprime p y := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hx0)
  have hdx : x.divisors.card = (e + 1) * y.divisors.card := by
    rw [← hxy, (hcop.pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
  have hpx : p * x = p ^ (e + 1) * y := by rw [← hxy, pow_succ', mul_assoc]
  have hdpx : (p * x).divisors.card = (e + 2) * y.divisors.card := by
    rw [hpx, (hcop.pow_left (e + 1)).card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
  have hdy : (0 : ℝ) < y.divisors.card := by
    exact_mod_cast card_pos.mpr (Nat.nonempty_divisors.mpr hy0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have ht := Real.rpow_pos_of_pos hx' t
  have ht' := Real.rpow_pos_of_pos hp0 t
  unfold score at he
  rw [hdpx, hdx, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow hp0.le hx'.le,
    div_eq_div_iff ht.ne' (mul_pos ht' ht).ne'] at he
  change (p : ℝ) ^ t = (((e + 1 : ℕ) : ℝ) + 1) / ((e + 1 : ℕ) : ℝ)
  apply (eq_div_iff (by positivity)).mpr
  apply mul_right_cancel₀ (mul_pos hdy ht).ne'
  push_cast at he ⊢
  linear_combination he

private lemma at_step (i p a : ℕ) (eq : factor (i + 1) = p) (idx : visits p i + 1 = a) :
    (p : ℝ) ^ crossing i = ((a : ℝ) + 1) / (a : ℝ) := by
  obtain ⟨hp, hn⟩ := factor_step i
  rw [eq] at hp hn
  obtain ⟨_, wm, wn⟩ := crossing_wins i
  rw [hn] at wn
  have h := tied_step (product_pos i) hp
    (le_antisymm (wn _ (product_pos i)) (wm _ (Nat.mul_pos hp.pos (product_pos i))))
  rwa [valuation_visits, idx] at h

private lemma occurs (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    ∃ i : ℕ, factor (i + 1) = p ∧ visits p i + 1 = a := by
  classical
  let t := Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ht : 0 < t :=
    div_pos (Real.log_pos ((one_lt_div ha0).mpr (by linarith))) (Real.log_pos hp1)
  obtain ⟨n, hn, hw, hf⟩ := has_maximum t ht
  have hv : n.factorization p = a := by
    have hpow : (p : ℝ) ^ t = ((a : ℝ) + 1) / (a : ℝ) := by
      unfold t
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < p), mul_comm,
        div_mul_cancel₀ _ (Real.log_pos hp1).ne', Real.exp_log (by positivity)]
    have hval : 1 / (((a : ℝ) + 1) / (a : ℝ) - 1) = (a : ℝ) := by
      field_simp [ha0.ne']
      ring
    rw [hf p hp, hpow, hval, Nat.floor_natCast]
  have hmem : Member n := by
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (hv ▸ ha : 0 < n.factorization p).ne'
    exact (member_iff n).mpr ⟨hp.one_lt.trans_le (Nat.le_of_dvd hn hpn), hn, t, ht, hw⟩
  have attain : ∃ j : ℕ, a ≤ visits p j := by
    refine ⟨Nat.count Member n + 1, ?_⟩
    rw [← valuation_visits, productAt, Nat.nth_count hmem, hv]
  obtain ⟨j, hj⟩ := attain
  clear hmem hv hf hn hw n
  induction j with
  | zero => simp [visits] at hj; omega
  | succ i ih =>
    by_cases hi : a ≤ visits p i
    · exact ih hi
    · rw [visits_step] at hj
      split at hj
      · exact ⟨i, by assumption, by omega⟩
      · omega

/-- Every occurrence yields the stated prime-power threshold. Every prime p
at every positive level a occurs exactly once. The order is strictly decreasing. -/
theorem threshold_order :
    StrictAnti crossing ∧
    (∀ i : ℕ, 0 < crossing i ∧ ∀ p a : ℕ, factor (i + 1) = p → visits p i + 1 = a →
      (p : ℝ) ^ crossing i = ((a : ℝ) + 1) / (a : ℝ)) ∧
    ∀ p a : ℕ, p.Prime → 0 < a → ∃! i : ℕ, factor (i + 1) = p ∧ visits p i + 1 = a := by
  have hanti : StrictAnti crossing := strictAnti_nat_of_succ_lt (fun i => (parameter_windows i).2.1)
  refine ⟨hanti, fun i => ⟨(crossing_wins i).1, at_step i⟩, ?_⟩
  intro p a hp ha
  obtain ⟨i, eq, idx⟩ := occurs p a hp ha
  refine ⟨i, ⟨eq, idx⟩, fun j hj => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact hanti.injective ((Real.strictMono_rpow_of_base_gt_one hp1).injective
    ((at_step j p a hj.1 hj.2).trans (at_step i p a eq idx).symm))

end OEIS705
