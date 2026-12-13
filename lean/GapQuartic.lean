import GapFinish
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Conditional arithmetic application of moving binary forms

The hypothesis is a rational, split, integral specialization. In particular
there is no hidden "powerful" condition on points in the hypothesis.
The general moving-forms theorem itself is not imported.
-/

namespace Gap364.Quartic

/-- The logarithm of the product of the distinct prime factors. -/
noncomputable def count (N : ℕ) : ℝ := ∑ p ∈ N.primeFactors, Real.log p

/-- Sup norm of the primitive coefficient vector of XY(X+aY)(X+bY). -/
def size (a b : ℕ) : ℕ := max 1 (max (a+b) (a*b))

/-- Theorem B specialization at (n:1), eta = 1/4, after interpreting
    projective heights and reductions over the rational field. -/
def Input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n a b : ℕ, 0 < n → 0 < a → a < b →
    (7/4 : ℝ) * Real.log n ≤ count (n*(n+a)*(n+b)) + C * (1 + Real.log (size a b))

theorem powerful_mul {m n : ℕ} (hm : m.Powerful) (hn : n.Powerful) :
    (m*n).Powerful := by
  intro p hp
  obtain ⟨hpr, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
  rcases hpr.dvd_mul.mp hdvd with h | h
  · have hm0 : m ≠ 0 := left_ne_zero_of_mul hne
    exact dvd_mul_of_dvd_left (hm p (hpr.mem_primeFactors h hm0)) n
  · have hn0 : n ≠ 0 := right_ne_zero_of_mul hne
    exact dvd_mul_of_dvd_right (hn p (hpr.mem_primeFactors h hn0)) m

theorem count_le {N : ℕ} (hN : N.Powerful) : 2 * count N ≤ Real.log N := by
  rw [count, Finset.mul_sum, Real.log_nat_eq_sum_factorization N]
  unfold Finsupp.sum
  rw [Nat.support_factorization]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have he : 2 ≤ N.factorization p := (hpr.pow_dvd_iff_le_factorization hn).mp (hN p hp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (Real.log_natCast_nonneg p)

private theorem log_product {n a b : ℕ} (h : Near n a b) :
    Real.log ((n*(n+a)*(n+b) : ℕ) : ℝ) ≤ 3 * Real.log n + 2 * Real.log b := by
  have hn := h.hn
  have hb := h.hb
  have hbn := h.hbn
  have hab := h.hab
  have hz : n+b ≤ n*b := by nlinarith [Nat.mul_le_mul_left n hb]
  have hy : n+a ≤ n*b := by omega
  have hW : n*(n+a)*(n+b) ≤ n^3 * b^2 := by
    calc
      _ ≤ n*(n*b)*(n*b) := Nat.mul_le_mul (Nat.mul_le_mul_left n hy) hz
      _ = n^3 * b^2 := by ring
  have hR : ((n*(n+a)*(n+b) : ℕ) : ℝ) ≤ (n : ℝ)^3 * (b : ℝ)^2 := by
    exact_mod_cast hW
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  simpa only [Nat.cast_mul, Nat.cast_add] using hlog

private theorem log_size {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 + Real.log (size a b) ≤ ((Real.log 2)⁻¹ + 2) * Real.log b := by
  have hb : 2 ≤ b := by omega
  have hH : size a b ≤ b^2 := by
    unfold size
    refine max_le (by nlinarith) (max_le (by nlinarith) ?_)
    exact (Nat.mul_le_mul_right b hab.le).trans_eq (pow_two b).symm
  have hHpos : 0 < size a b := (show 0 < (1 : ℕ) by decide).trans_le (le_max_left _ _)
  have hHR : (size a b : ℝ) ≤ (b : ℝ)^2 := by exact_mod_cast hH
  have hlog := Real.log_le_log (by positivity) hHR
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have h1 : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log b := by
    rw [le_inv_mul_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), mul_one]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  rw [add_mul]
  exact add_le_add h1 hlog

/-- A logarithmic constant independent of n, a, b. -/
theorem to_logBound (input : Input) : LogBound := by
  obtain ⟨C, hC, h⟩ := input
  refine ⟨4 + 4*C*((Real.log 2)⁻¹ + 2), ?_⟩
  intro n a b near
  have hA := h n a b near.hn near.ha near.hab
  have hB := (count_le (powerful_mul (powerful_mul near.p0 near.p1) near.p2)).trans
      (log_product near)
  have hD := mul_le_mul_of_nonneg_left (log_size near.ha near.hab) hC
  linarith

theorem conditional_strong (input : Input) :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c :=
  finish (to_logBound input)

end Gap364.Quartic
