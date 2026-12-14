import CAFormula

-- Sudharsan Rajendiran, statements/oeis-a110464.lean, Left to Solve
-- f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd. Definition unchanged.
-- Replaced the import, omitted the introduction and isolated the theorem.
namespace OMA.S_oeis_a110464

/-- `m` is an oddly colossally abundant number. -/
def OddlyCA (m : ℕ) : Prop :=
  Odd m ∧ 1 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, Odd k → 1 < k →
    (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
      (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε)

end OMA.S_oeis_a110464
