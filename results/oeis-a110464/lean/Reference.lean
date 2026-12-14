import Mathlib

/-!
# Independent reference for OEIS A110464

Read from `statements/oeis-a110464.lean` in `lefttosolve2/open-math-agents`
at `f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd`, credited there to Sudharsan Rajendiran.
Each candidate has its own positive real exponent. Ties are allowed.
-/

namespace Independent110464

def Reference : Prop :=
  ∀ a b : ℕ,
    (Odd a ∧ 1 < a ∧
      ∃ x : ℝ, 0 < x ∧
        ∀ k : ℕ, Odd k → 1 < k →
          (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + x) ≤
          (ArithmeticFunction.sigma 1 a : ℝ) / (a : ℝ) ^ (1 + x)) →
    (Odd b ∧ 1 < b ∧
      ∃ y : ℝ, 0 < y ∧
        ∀ k : ℕ, Odd k → 1 < k →
          (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + y) ≤
          (ArithmeticFunction.sigma 1 b : ℝ) / (b : ℝ) ^ (1 + y)) →
    a < b →
    (∀ c : ℕ, a < c → c < b →
      ¬ (Odd c ∧ 1 < c ∧
        ∃ z : ℝ, 0 < z ∧
          ∀ k : ℕ, Odd k → 1 < k →
            (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + z) ≤
            (ArithmeticFunction.sigma 1 c : ℝ) / (c : ℝ) ^ (1 + z))) →
    ∃ p : ℕ, Nat.Prime p ∧ b = p * a

end Independent110464
