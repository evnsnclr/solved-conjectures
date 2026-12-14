import AxFull

/-! A polynomial evaluated strictly below the absolute values of all its roots
has no cancellation that enlarges any coefficient term. Apply this to a
translated derivative. In residue characteristic zero the natural-number
factors in the differentiated polynomial are units. -/

namespace TarskiAx
open Polynomial

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {x b : K} {p : K[X]}

def Dominates (v : Valuation K Γ) (x : K) (p : K[X]) : Prop :=
  ∀ i : ℕ, v (p.coeff i * x^i) ≤ v (p.eval x)

lemma Dominates.const (c : K) : Dominates v x (C c) := by
  intro i
  cases i with
  | zero => simp
  | succ i => simp only [coeff_C, Nat.succ_ne_zero, if_false, zero_mul, map_zero]; exact zero_le

lemma Dominates.step (h : Dominates v x p) (hb : v x < v b) :
    Dominates v x (p * (X - C b)) := by
  have aux (i : ℕ) (y : K) (hy : v y ≤ v b) :
      v (p.coeff i * x^i * y) ≤ v (p.eval x) * v b := by
    rw [map_mul]
    exact mul_le_mul (h i) hy zero_le zero_le
  intro i
  rw [eval_mul, eval_sub, eval_X, eval_C, v.map_mul (p.eval x), v.map_sub_eq_of_lt_right hb,
    mul_sub, coeff_sub, coeff_mul_C, sub_mul, mul_right_comm (p.coeff i) b]
  apply v.map_sub_le _ (aux i b le_rfl)
  cases i with
  | zero => rw [coeff_mul_X_zero, zero_mul, map_zero]; exact zero_le
  | succ i =>
    rw [coeff_mul_X, pow_succ, ← mul_assoc]
    exact aux i x hb.le

theorem dominates_of_roots [IsAlgClosed K]
    (h : ∀ b : K, p.eval b = 0 → v x < v b) : Dominates v x p := by
  have aux (s : Multiset K) (hs : ∀ b ∈ s, v x < v b) (c : K) :
      Dominates v x (C c * (s.map (X - C ·)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, mul_one]
      exact Dominates.const _
    | @cons b s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C b), ← mul_assoc]
      exact (ih (fun a ha => hs _ (Multiset.mem_cons_of_mem ha))).step
        (hs b (Multiset.mem_cons_self ..))
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact aux p.roots (fun b hb => h b (isRoot_of_mem_roots hb)) _

variable {B : Type} [Field B] [CharZero B] [Algebra B K]

lemma all_terms (H : Scale B v) (hp : p.eval x = 0)
    (hd : Dominates v x p.derivative) :
    ∀ i : ℕ, v (p.coeff i * x^i) ≤ v (p.derivative.eval x) * v x := by
  have h (i : ℕ) : v (p.coeff (i+1) * x^(i+1)) ≤ v (p.derivative.eval x) * v x := by
    have hi := hd i
    rw [coeff_derivative, mul_right_comm, map_mul, ← Nat.cast_succ,
      H.nat _ (Nat.succ_ne_zero _), mul_one] at hi
    rw [pow_succ, ← mul_assoc, map_mul]
    exact mul_le_mul_of_nonneg_right hi zero_le
  intro i
  cases i with
  | succ n => exact h n
  | zero =>
    rw [eval_eq_sum_range, Finset.sum_range_succ'] at hp
    rw [eq_neg_of_add_eq_zero_right hp, v.map_neg]
    exact v.map_sum_le (fun i _ => h i)

end TarskiAx
