import Mathlib

/-!
Reference from Left to Solve, statements/wp-szpiro-s-conjecture.lean
at 2c7498d1b0883f7ed84e574669756e58e53cd50f, credited to @LordMike.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see ../results/alaoglu-erdos/lean/LICENSE-LTS.

This extraction changes the namespace and turns the theorem type into a
proposition. It keeps the conductor body and imports no proposed proof.
-/

namespace SzpiroReference

open Classical in
/-- Conductor, up to a bounded factor: `p` at multiplicative, `p ^ 2` at additive primes. -/
noncomputable def N (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors, if h : p.Prime then
    (haveI := Fact.mk h
     if (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] then p else p ^ 2)
  else 1

def target : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * (N W : ℝ) ^ (6 + ε)

end SzpiroReference
