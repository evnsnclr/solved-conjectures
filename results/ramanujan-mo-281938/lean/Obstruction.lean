import MO.H1
import MO.H2

/-!
An independent check of the reduction's scope. This file has no AE, OpenAI or MO
solution import. It uses @julianibarz's two structural proofs and reduction.
The converse formalizes the double jump described by Carlos in MO 281938 and
the proof specialist's predecessor argument. This file is not used by the root.
-/

namespace MOObstruction
open OMA OMA.S_mo_281938

def Ratios : Prop :=
  ∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Nat.nth IsSHC (j + 1) = p * Nat.nth IsSHC j

def NoDouble : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

-- Direct divisor bound, as in the statement specialist's convention check.
private theorem one : IsSHC 1 := by
  refine ⟨le_rfl, 2, by norm_num, ?_⟩
  intro k hk
  refine ⟨fun h => False.elim ((not_lt_of_ge hk) h), ?_⟩
  intro h
  have hk' : (1 : ℝ) < k := by exact_mod_cast h
  have hd : (k.divisors.card : ℝ) ≤ k := by exact_mod_cast Nat.card_divisors_le_self k
  rw [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, div_one,
    Real.rpow_two, div_lt_one (by positivity)]
  exact hd.trans_lt (by nlinarith)

private lemma level {p a : ℕ} {t : ℝ} (ha : 0 < a)
    (hpa : (p : ℝ) ^ t = ((a : ℝ) + 1) / (a : ℝ)) :
    1 / ((p : ℝ) ^ t - 1) = (a : ℝ) := by
  rw [hpa]
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  field_simp [ha0]
  ring

/-- Decreasing the parameter cannot decrease any exponent.
    This argument follows R1's floor antitonicity proof. -/
private lemma anti {p : ℕ} {x y : ℝ} (hp : p.Prime) (hx : 0 < x) (h : x ≤ y) :
    Nat.floor (1 / ((p : ℝ) ^ y - 1)) ≤ Nat.floor (1 / ((p : ℝ) ^ x - 1)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply Nat.floor_mono
  exact one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_rpow h1 hx))
    (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le h1.le h) 1)

private lemma fall {p a : ℕ} {t u : ℝ} (hp : p.Prime) (ht : 0 < t) (htu : t < u)
    (ha : 0 < a) (hpa : (p : ℝ) ^ t = ((a : ℝ) + 1) / (a : ℝ)) :
    Nat.floor (1 / ((p : ℝ) ^ u - 1)) < Nat.floor (1 / ((p : ℝ) ^ t - 1)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx := sub_pos.mpr (Real.one_lt_rpow h1 ht)
  have hy := sub_pos.mpr (Real.one_lt_rpow h1 (ht.trans htu))
  rw [level ha hpa, Nat.floor_natCast, Nat.floor_lt (by positivity)]
  rw [← level ha hpa]
  exact one_div_lt_one_div_of_lt hx
    (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt h1 htu) 1)

/-- A single simultaneous threshold would already invalidate a prime step. -/
theorem necessity (ratio : Ratios) : NoDouble := by
  classical
  intro p q a b hp hq hpq ha hb t ht hpa hqb
  obtain ⟨n, hn, vn⟩ := mo281938H1 t ht
  have hn0 : n ≠ 0 := by have := hn.1; omega
  have hn1 : 1 < n := by
    have hnp := vn p hp
    rw [level ha hpa, Nat.floor_natCast] at hnp
    by_contra! h
    have he : n = 1 := by omega
    simp [he] at hnp
    omega
  have hcnt := Nat.count_strict_mono one hn1
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.count IsSHC n ≠ 0 by omega)
  have enumerated := Nat.nth_count hn
  rw [hj] at enumerated
  let m := Nat.nth IsSHC j
  have hi := R_mo_281938_R1.infinite_isSHC mo281938H1
  have hm : IsSHC m := Nat.nth_mem_of_infinite hi j
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hmn : m < n := (Nat.nth_strictMono hi (Nat.lt_succ_self j)).trans_eq enumerated
  obtain ⟨r, hr, hrm⟩ := ratio j
  have hprod : n = r * m := enumerated.symm.trans hrm
  obtain ⟨u, hu, vm⟩ := mo281938H2 m hm
  have htu : t < u := by
    by_contra! hut
    have hd : n ∣ m := by
      apply (Nat.factorization_le_iff_dvd hn0 hm0).mp
      intro s
      by_cases hs : s.Prime
      · rw [vn s hs, vm s hs]
        exact anti hs hu hut
      · simp [Nat.factorization_eq_zero_of_not_prime _ hs]
    exact hmn.not_ge (Nat.le_of_dvd hm.1 hd)
  have only : ∀ s c : ℕ, s.Prime → 0 < c →
      (s : ℝ) ^ t = ((c : ℝ) + 1) / (c : ℝ) → s = r := by
    intro s c hs hc hsc
    have hlt : m.factorization s < n.factorization s := by
      rw [vm s hs, vn s hs]
      exact fall hs ht htu hc hsc
    by_contra hsr
    rw [hprod, Nat.factorization_mul hr.ne_zero hm0, Finsupp.add_apply, hr.factorization,
      Finsupp.single_eq_of_ne hsr, zero_add] at hlt
    exact lt_irrefl _ hlt
  exact hpq ((only p a hp ha hpa).trans (only q b hq hb hqb).symm)

theorem ratio_iff_h3 : Ratios ↔ R_mo_281938_R1.H3 :=
  ⟨fun ratio p q a b hp hq hpq ha hb t ht _hirr =>
      necessity ratio p q a b hp hq hpq ha hb t ht,
   R_mo_281938_R1.main mo281938H1 mo281938H2⟩

theorem ratio_iff_noDouble : Ratios ↔ NoDouble :=
  ⟨necessity, fun h => ratio_iff_h3.mpr fun p q a b hp hq hpq ha hb t ht _hirr =>
    h p q a b hp hq hpq ha hb t ht⟩

#print axioms ratio_iff_h3
#print axioms ratio_iff_noDouble
end MOObstruction
