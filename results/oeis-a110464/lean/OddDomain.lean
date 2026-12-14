import CAFormula

/-!
Odd-domain adaptations of kimihiro64, `Gain.lean` and `CAFormula.lean`
(54e2ba752ca1be47580d781b77fc6920b65b4584), using the local arithmetic
of Sky via @senamakel. Compare with 3, justify each competitor's parity,
and apply prime replacement only for odd primes.
-/

open CARatiosFC
namespace OddCA

private lemma prime_score {e : ℝ} {p : ℕ} (hp : p.Prime) :
    gEps e p = ((p : ℝ) + 1) / p / (p : ℝ) ^ e := by
  have u := gEps_prime_pow e p (0 + 1)
  rw [sig_succ hp, sig_zero, mul_one, Real.rpow_add (by exact_mod_cast hp.pos), Real.rpow_one] at u
  simp only [zero_add, pow_one] at u
  rw [u]
  field_simp

private lemma prime_lt_three {e : ℝ} (he : 0 < e) {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    gEps e p < gEps e 3 := by
  rw [prime_score hp, prime_score Nat.prime_three]
  have hp' : (3 : ℝ) < p := by exact_mod_cast h
  push_cast
  have hnum : ((p : ℝ) + 1) / p < (3 + 1 : ℝ) / 3 := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < p) (by norm_num : (0 : ℝ) < 3)]
    linarith
  apply lt_of_lt_of_le (div_lt_div_of_pos_right hnum (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) e))
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_le_rpow (by norm_num) hp'.le he.le)

/-- Above the first possible odd endpoint, a maximizer also dominates 1. -/
theorem include_one {e : ℝ} (he : 0 < e) {n : ℕ} (ho : Odd n) (hn : 3 < n)
    (best : ∀ k : ℕ, Odd k → 1 < k → gEps e k ≤ gEps e n) : 1 ≤ gEps e n := by
  by_contra! bad
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  let a := n.factorization p
  let k := n / p ^ a
  have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hd
  have hpa : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  have hk0 : 0 < k := Nat.ordCompl_pos p hn0
  have cop : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
  have fac : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have op : Odd p := ho.of_dvd_nat hd
  have ok : Odd k := ho.of_dvd_nat ⟨p ^ a, by rw [mul_comm, fac]⟩
  have hk : k = 1 := by
    by_contra kn
    have weak := (best (p ^ a) op.pow hpa).trans_lt bad
    have sc : gEps e n < gEps e k := calc
      gEps e n = gEps e (p ^ a) * gEps e k := by rw [← gEps_mul_of_coprime e cop, fac]
      _ < 1 * gEps e k := mul_lt_mul_of_pos_right weak (gEps_pos e hk0.ne')
      _ = _ := one_mul _
    exact sc.not_ge (best k ok (by omega))
  rw [hk, mul_one] at fac
  have weak := (best p op hp.one_lt).trans_lt bad
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdelt : 1 < delta e p := by
    have v := gEps_prime_pow e p (0 + 1)
    rw [sig_succ hp, sig_zero, mul_one] at v
    simp only [zero_add, pow_one] at v
    rw [v, div_lt_one (Real.rpow_pos_of_pos pp _)] at weak
    unfold delta
    linarith
  have dec : StrictAnti (fun b : ℕ => gEps e (p ^ b)) := by
    apply strictAnti_nat_of_succ_lt
    intro b
    apply sub_neg.mp
    rw [gEps_succ_sub e hp]
    have hs : 1 ≤ sig p b := (le_add_of_nonneg_left (Nat.cast_nonneg b)).trans (sig_ge hp b)
    have hb : 1 < delta e p * sig p b :=
      hdelt.trans_le (le_mul_of_one_le_right (by linarith) hs)
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos (Real.rpow_pos_of_pos pp _) _)
  have ha1 : a = 1 := by
    by_contra ne
    have c : gEps e (p ^ a) < gEps e (p ^ 1) := dec (by omega : 1 < a)
    rw [fac, pow_one] at c
    exact c.not_ge (best p op hp.one_lt)
  rw [ha1, pow_one] at fac
  have np : n.Prime := fac ▸ hp
  exact (prime_lt_three he np hn).not_ge (best 3 (by decide) (by omega))

/-- Vary a single odd prime exponent. The replacement can equal 1. -/
theorem maxExp_of_odd {e : ℝ} {n : ℕ} (ho : Odd n) (hn : 1 < n)
    (best : ∀ k : ℕ, Odd k → gEps e k ≤ gEps e n)
    {p : ℕ} (hp : p.Prime) (op : Odd p) : IsMaxExp e p (n.factorization p) := by
  intro b
  have hn0 : n ≠ 0 := by omega
  let a := n.factorization p
  let k := n / p ^ a
  have hnk : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have ok : Odd k := ho.of_dvd_nat ⟨p ^ a, by rw [mul_comm, hnk]⟩
  have hk0 : k ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
  have hcop : (p ^ b).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left b
  have hcop' : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
  have h := best (p ^ b * k) (op.pow.mul ok)
  rw [gEps_mul_of_coprime e hcop, ← hnk, gEps_mul_of_coprime e hcop'] at h
  exact le_of_mul_le_mul_right h (gEps_pos e hk0)

end OddCA
