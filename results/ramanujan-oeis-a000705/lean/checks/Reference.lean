import Mathlib

/-! Independent proposition copies from the pinned statement and R1. -/
namespace Reference

def IsSHC (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

def root : Prop :=
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m

def h1 : Prop :=
∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m < n →
    ∀ ε : ℝ, 0 < ε →
    (∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
        (m.divisors.card : ℝ) / (m : ℝ) ^ ε) →
    (∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
        (n.divisors.card : ℝ) / (n : ℝ) ^ ε) →
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨
      ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        0 < a ∧ 0 < b ∧
        (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) ∧
        (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)

def h2 : Prop :=
∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

end Reference
