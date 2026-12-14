import OEIS.Domain

/-!
Auxiliary existence and infinitude only. Adapted from @julianibarz's public
mo-281938.R1.H1 and mo-281938.R1, efd9f219734fd1719e0741ccba32058836d4cb1f.
Recheck the primewise product for the weak global maximization problem.
No MO predicate, ratio theorem, or transfer from a strict convention is used.
-/

namespace OEIS705
open Finset OMA.S_oeis_a000705

/-- Local prime factor score f_p(j) = (j + 1) / p^(j * ε) is maximized at e = ⌊1/(p^ε - 1)⌋,
    and strictly smaller for all j > e. -/
lemma local_score_max {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    let e := Nat.floor (1 / ((p : ℝ) ^ ε - 1))
    (∀ j : ℕ, ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) ∧
    (∀ j : ℕ, e < j → ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) := by
  intro e
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpε_gt1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := by linarith
  have hpε_sub : 0 < (p : ℝ) ^ ε - 1 := sub_pos.mpr hpε_gt1
  have hstep_le : ∀ j : ℕ, j < e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hpε_pos)]
    have hje : ((j + 1 : ℕ) : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := by
      have h1 : (j + 1 : ℕ) ≤ e := hj
      have h2 : (e : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast h1) h2
    rw [le_div_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hstep_gt : ∀ j : ℕ, e ≤ j →
      (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) <
        ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_lt_div_iff₀ (mul_pos hpow_pos hpε_pos) hpow_pos]
    have hje : 1 / ((p : ℝ) ^ ε - 1) < ((j + 1 : ℕ) : ℝ) := by
      have h1 : 1 / ((p : ℝ) ^ ε - 1) < (e : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (e : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast
      linarith
    rw [div_lt_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hgt_all : ∀ j : ℕ, e < j →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
    induction d with
    | zero => exact hstep_gt e le_rfl
    | succ d ih =>
      have h1 := hstep_gt (e + d + 1) (by omega)
      have h2 := ih (by omega)
      have heq : e + (d + 1) + 1 = (e + d + 1) + 1 := by omega
      rw [heq]
      exact lt_trans h1 h2
  have hle_all : ∀ j : ℕ, j ≤ e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => simp at hd; rw [hd]
    | succ d ih =>
      have hjlt : j < e := by omega
      exact le_trans (hstep_le j hjlt) (ih (j + 1) (by omega) (by omega))
  refine ⟨fun j => ?_, hgt_all⟩
  by_cases h : j ≤ e
  · exact hle_all j h
  · exact le_of_lt (hgt_all j (by omega))

/-- Multiplicative expansion of d(k) / k^ε over any finite set of primes containing k.primeFactors. -/
lemma div_rpow_eq_prod {k : ℕ} (hk : k ≠ 0) {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) (ε : ℝ) :
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε =
      ∏ p ∈ S, ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
  have hk_prod : k = ∏ p ∈ S, p ^ k.factorization p := by
    have h1 : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      have h := Nat.prod_factorization_pow_eq_self hk
      rwa [Finsupp.prod, Nat.support_factorization] at h
    conv_lhs => rw [← h1]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hd_prod : k.divisors.card = ∏ p ∈ S, (k.factorization p + 1) := by
    rw [Nat.card_divisors hk]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hnum : (k.divisors.card : ℝ) = ∏ p ∈ S, ((k.factorization p : ℝ) + 1) := by
    rw [hd_prod, Nat.cast_prod]
    congr 1; ext p; push_cast; rfl
  have hden : (k : ℝ) ^ ε = ∏ p ∈ S, (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
    conv_lhs => rw [hk_prod]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow S (fun i => ((i ^ k.factorization i : ℕ) : ℝ))
      (fun p _ => Nat.cast_nonneg _)]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [hnum, hden, Finset.prod_div_distrib]

/-- A finite prime product maximizes the score at this very exponent. -/
theorem has_maximum (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε) ∧
      ∀ p : ℕ, p.Prime → n.factorization p = Nat.floor (1 / ((p : ℝ) ^ ε - 1)) := by
  let B : ℕ := Nat.floor ((2 : ℝ) ^ (1 / ε)) + 1
  let P : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let e : ℕ → ℕ := fun p => Nat.floor (1 / ((p : ℝ) ^ ε - 1))
  let n : ℕ := ∏ p ∈ P, p ^ e p
  have hn_pos : 0 < n := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.pow_pos (Finset.mem_filter.mp hp).2.pos
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  have he_zero_outside : ∀ p : ℕ, p.Prime → p ∉ P → e p = 0 := by
    intro p hp hpP
    have hge : B + 1 ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hpP (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
    have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) < (B : ℝ) := by
        dsimp [B]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show B ≤ p by omega)
      linarith
    have hpε_gt2 : (2 : ℝ) < (p : ℝ) ^ ε := by
      have h1 : ((2 : ℝ) ^ (1 / ε)) ^ ε < (p : ℝ) ^ ε :=
        Real.rpow_lt_rpow (by positivity) hp_gt hε
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
        Real.rpow_one] at h1
      exact h1
    dsimp [e]
    rw [Nat.floor_eq_zero]
    rw [div_lt_one (by linarith)]
    linarith
  have hnfac : ∀ p : ℕ, p.Prime → n.factorization p = e p := by
    intro p hp
    have hfac_prod : n.factorization = ∑ q ∈ P, (q ^ e q).factorization := by
      apply Nat.factorization_prod
      intro q hq
      exact Nat.ne_of_gt (Nat.pow_pos (Finset.mem_filter.mp hq).2.pos)
    rw [hfac_prod, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ P, (q ^ e q).factorization p = if q = p then e p else 0 := by
      intro q hq
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqP.factorization]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hpP : p ∈ P
    · simp [hpP]
    · simp [hpP, he_zero_outside p hp hpP]
  refine ⟨n, hn_pos, fun k hk1 => ?_, hnfac⟩
  have hk0 : k ≠ 0 := by omega
  let S : Finset ℕ := k.primeFactors ∪ n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (Nat.mem_primeFactors.mp h).1
  have hk_eq := div_rpow_eq_prod hk0 (S := S) Finset.subset_union_left ε
  have hn_eq := div_rpow_eq_prod hn0 (S := S) Finset.subset_union_right ε
  have hterm_pos : ∀ p ∈ S, ∀ j : ℕ, 0 < ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro p hp j
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hp).pos
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hp_pos _)
  have hterm_le : ∀ p ∈ S,
      ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) ≤
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp' := hS_prime p hp
    rw [hnfac p hp']
    exact (local_score_max hp' hε).1 (k.factorization p)
  rw [hk_eq, hn_eq]
  exact Finset.prod_le_prod₀ (fun p hp => le_of_lt (hterm_pos p hp _)) hterm_le

/-- At the threshold ε = log((a+1)/a) / log p, we have p^ε = (a+1)/a. -/
private lemma rpow_threshold {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (p : ℝ) ^ (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)) =
      ((a : ℝ) + 1) / (a : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hfrac_pos : 0 < ((a : ℝ) + 1) / (a : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hp0, mul_comm, div_mul_cancel₀ _ hlogp, Real.exp_log hfrac_pos]

/-- At the threshold ε = log((a+1)/a) / log p, ⌊1 / (p^ε - 1)⌋ = a. -/
private lemma floor_at_threshold {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    Nat.floor (1 / ((p : ℝ) ^ (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)) - 1)) = a := by
  rw [rpow_threshold hp ha]
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hval : 1 / (((a : ℝ) + 1) / (a : ℝ) - 1) = (a : ℝ) := by
    field_simp [ha0]
    ring
  rw [hval, Nat.floor_natCast]

theorem infinite : {n : ℕ | Member n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro M
  let a : ℕ := M + 1
  have ha : 0 < a := by positivity
  let ε : ℝ := Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (2 : ℝ)
  have hε : 0 < ε := by
    apply div_pos
    · apply Real.log_pos
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      rw [one_lt_div ha0]
      linarith
    · exact Real.log_pos (by norm_num)
  obtain ⟨n, hn, hm, hfac⟩ := has_maximum ε hε
  have h2 : n.factorization 2 = a := by
    rw [hfac 2 Nat.prime_two]
    exact floor_at_threshold Nat.prime_two ha
  have hn0 : n ≠ 0 := by omega
  have hdvd : 2 ^ a ∣ n := h2 ▸ Nat.ordProj_dvd n 2
  have hle : 2 ^ a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have hlt : M < 2 ^ a := lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
  have hn2 : 1 < n := by
    have htwo : 1 < 2 ^ a := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.succ_ne_zero M)
    exact htwo.trans_le hle
  exact ⟨n, (member_iff n).mpr ⟨hn2, hn, ε, hε, hm⟩, lt_of_lt_of_le hlt hle⟩

end OEIS705
