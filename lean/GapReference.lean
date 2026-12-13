import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Two independent statement descriptions.
This module imports only Mathlib and is built separately from the application.
Full, Powerful, and the strong conclusion are adapted from Formal Conjectures
at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Apache 2.0,
Copyright 2025 The Formal Conjectures Authors.
Names are inside a separate namespace, and the conclusion is a definition.
-/

namespace Reference364

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := Full 2

def FormalTarget : Prop :=
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c

/-- A second description avoiding enumerators and finite prime factor sets. -/
def Squarefull (x : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ x → p * p ∣ x

def PositiveTriples : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
    Squarefull x → Squarefull y → Squarefull z →
    Real.rpow (x : ℝ) c < ((z - x : ℕ) : ℝ)

end Reference364

set_option pp.all true in
#print Reference364.FormalTarget
set_option pp.all true in
#print Reference364.PositiveTriples
