import RamanujanOEIS
import OEIS.Existence

/-!
The OEIS sequence is indexed starting at one. Extend the sequence of
products by the empty product at index zero. Divisibility and the primality
of the quotients are *proved* below, without presupposing exact division.
-/

namespace OEIS705
open OMA.S_oeis_a000705

theorem consecutive (m n : ℕ) (hm : Member m) (hn : Member n) (hmn : m < n)
    (hnext : ∀ k, m < k → k < n → ¬ Member k) : ∃ p : ℕ, p.Prime ∧ n = p * m := by
  refine OMA.S_oeis_a000705.main m n ((member_iff m).mp hm).2 ((member_iff n).mp hn).2 hmn ?_
  intro k hmk hkn hk
  exact hnext k hmk hkn ((member_iff k).mpr ⟨hm.1.trans hmk, hk⟩)

/-- A002201 with an extra value 1 at index 0. -/
noncomputable def productAt : ℕ → ℕ
  | 0 => 1
  | i + 1 => Nat.nth Member i

/-- The ratio defining A000705, at one-based indices. -/
noncomputable def factor (i : ℕ) : ℕ := productAt i / productAt (i - 1)

theorem first_product : productAt 1 = 2 := by
  classical
  have hu : Nat.nth Member 0 ≤ 2 :=
    (Nat.nth_monotone infinite (Nat.zero_le (Nat.count Member 2))).trans_eq
      (Nat.nth_count two_member)
  exact le_antisymm hu (Nat.nth_mem_of_infinite infinite 0).1

theorem product_pos (i : ℕ) : 0 < productAt i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i => exact lt_trans Nat.zero_lt_one (Nat.nth_mem_of_infinite infinite i).1

theorem product_step (i : ℕ) :
    ∃ p : ℕ, p.Prime ∧ productAt (i + 1) = p * productAt i := by
  cases i with
  | zero => exact ⟨2, Nat.prime_two, by rw [first_product, productAt, mul_one]⟩
  | succ i =>
    refine consecutive (Nat.nth Member i) (Nat.nth Member (i + 1))
      (Nat.nth_mem_of_infinite infinite i) (Nat.nth_mem_of_infinite infinite (i + 1))
      (Nat.nth_strictMono infinite (Nat.lt_succ_self i)) ?_
    intro k hlt hgt hk
    exact hgt.not_ge ((Nat.nth_add_one_le_iff infinite hk).mpr hlt)

theorem factor_step (i : ℕ) :
    (factor (i + 1)).Prime ∧ productAt (i + 1) = factor (i + 1) * productAt i := by
  obtain ⟨p, hp, h⟩ := product_step i
  have hq : factor (i + 1) = p := by
    rw [factor, Nat.add_sub_cancel, h, Nat.mul_div_cancel _ (product_pos i)]
  rw [hq]
  exact ⟨hp, h⟩

theorem prime (i : ℕ) (hi : 0 < i) : (factor i).Prime := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (factor_step j).1

theorem first_factor : factor 1 = 2 := by
  rw [factor, first_product, Nat.sub_self, productAt, Nat.div_one]

theorem product_formula (n : ℕ) :
    productAt n = ∏ i ∈ Finset.range n, factor (i + 1) := by
  induction n with
  | zero => simp [productAt]
  | succ i ih => rw [Finset.prod_range_succ, (factor_step i).2, ih, mul_comm]

/-- Literal one-based prefix product and prime-factor claim for the OEIS definition. -/
theorem a000705 (n : ℕ) (hn : 0 < n) :
    (factor n).Prime ∧ Nat.nth Member (n - 1) = ∏ i ∈ Finset.range n, factor (i + 1) := by
  refine ⟨prime n hn, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact product_formula (j + 1)

end OEIS705
