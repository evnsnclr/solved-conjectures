import Support
import OddDomain
import AlaogluErdos

/-!
# Consecutive oddly colossally abundant numbers

Adapts kimihiro64's ordinary-ratio argument in RatioBridge.lean
(54e2ba752ca1be47580d781b77fc6920b65b4584) to odd competitors.
We use the already proved two-prime theorem from this collection.
For the endpoint 3 only the *larger* maximizer needs the extension lemma.
-/

open CARatiosFC

namespace OddCA

/-- Use the exponent ε, rather than 1 + ε, in the rational-powers theorem. -/
theorem no_two_ties {e : ℝ} (he : 0 < e) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (ht : Tie e p) : ¬ Tie e q := by
  intro htq
  obtain ⟨z, hz⟩ :=
    ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
      p q e hp hq ne (tie_rpow_rat hp ht) (tie_rpow_rat hq htq)
  have lt1 := tie_lt_one hp ht
  rw [hz] at he lt1
  have h0 : 0 < z := by exact_mod_cast he
  have h1 : z < 1 := by exact_mod_cast lt1
  omega

/-- Classify a pair at a shared exponent. The comparison with 1 is derived here. -/
theorem ratio {e : ℝ} (he : 0 < e) {m n : ℕ}
    (om : Odd m) (on' : Odd n) (hm : 1 < m) (hmn : m < n)
    (bm : ∀ k : ℕ, Odd k → 1 < k → gEps e k ≤ gEps e m)
    (bn : ∀ k : ℕ, Odd k → 1 < k → gEps e k ≤ gEps e n) :
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hm3 : 3 ≤ m := by obtain ⟨a, ha⟩ := om; omega
  have hn3 : 3 < n := hm3.trans_lt hmn
  have bestn (k : ℕ) (ok : Odd k) : gEps e k ≤ gEps e n := by
    rcases eq_or_ne k 1 with rfl | h
    · rw [gEps_one]
      exact include_one he on' hn3 bn
    · exact bn k ok (by obtain ⟨a, ha⟩ := ok; omega)
  -- Even when m = 3, comparison with 1 follows by transitivity through n.
  have bestm (k : ℕ) (ok : Odd k) : gEps e k ≤ gEps e m :=
    (bestn k ok).trans (bm n on' (hm.trans hmn))
  have exps (p : ℕ) (hp : p.Prime) (op : Odd p) :=
    And.intro ((isMaxExp_iff he hp _).mp (maxExp_of_odd om hm bestm hp op))
      ((isMaxExp_iff he hp _).mp (maxExp_of_odd on' (hm.trans hmn) bestn hp op))
  -- If no coordinate increased, n would divide m.
  obtain ⟨p, hp, lt⟩ : ∃ p, p.Prime ∧ m.factorization p < n.factorization p := by
    by_contra! hall
    exact (not_le_of_gt hmn) (Nat.le_of_dvd (by omega) (factorization_le_of hn0 hm0 hall))
  have op := on'.of_dvd_nat (Nat.dvd_of_factorization_pos (Nat.zero_le _ |>.trans_lt lt).ne')
  obtain ⟨ht, hsucc⟩ : Tie e p ∧ n.factorization p = m.factorization p + 1 := by
    obtain ⟨hm', hn'⟩ := exps p hp op
    rcases hm' with hm' | ⟨_, hm'⟩ <;> rcases hn' with hn' | ⟨ht, hn'⟩
    · omega
    · exact ⟨ht, by omega⟩
    · omega
    · omega
  have other (q : ℕ) (hq : q.Prime) (ne : p ≠ q) : n.factorization q = m.factorization q := by
    by_cases oq : Odd q
    · have unique := no_two_ties he hp hq ne ht
      obtain ⟨hm', hn'⟩ := exps q hq oq
      exact (hn'.resolve_right (fun u => unique u.1)).trans
        (hm'.resolve_right (fun u => unique u.1)).symm
    · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬q ∣ n from fun h => oq (on'.of_dvd_nat h)),
          Nat.factorization_eq_zero_of_not_dvd (show ¬q ∣ m from fun h => oq (om.of_dvd_nat h))]
  refine ⟨p, hp, Nat.factorization_inj hn0 (mul_ne_zero hp.ne_zero hm0) ?_⟩
  rw [Nat.factorization_mul hp.ne_zero hm0]
  ext q
  rw [Finsupp.add_apply]
  by_cases hq : q.Prime
  · by_cases ne : p = q
    · subst q
      rw [hp.factorization_self, hsucc, add_comm]
    · have hnd : ¬ q ∣ p := fun hdiv => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, other q hq ne]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end OddCA

-- Sudharsan Rajendiran's LTS statement with its proof supplied.
namespace OMA.S_oeis_a110464

theorem main : ∀ m m' : ℕ, OddlyCA m → OddlyCA m' → m < m' →
    (∀ j : ℕ, m < j → j < m' → ¬ OddlyCA j) → ∃ p : ℕ, p.Prime ∧ m' = p * m := by
  intro m n hm hn hmn gap
  obtain ⟨e, he, bm, bn⟩ := OddCA.shared hm hn hmn gap
  exact OddCA.ratio he hm.1 hn.1 hm.2.1 hmn bm bn

end OMA.S_oeis_a110464
