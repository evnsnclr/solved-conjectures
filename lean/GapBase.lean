import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
A minimal statement environment for the present Erdős 364 strong project.
Nat.Full and Nat.Powerful below have the definitions from Formal Conjectures,
FormalConjecturesForMathlib/Data/Nat/Full.lean (2025 The Formal Conjectures Authors,
Apache-2.0). No open problem, conjectural axiom or other theorem is imported
from Formal Conjectures. This file needs only Mathlib.
-/
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

namespace Gap364

structure Near (n a b : ℕ) : Prop where
  ha : 0 < a
  hab : a < b
  hbn : b ≤ n
  p0 : n.Powerful
  p1 : (n+a).Powerful
  p2 : (n+b).Powerful

theorem Near.hb {n a b : ℕ} (h : Near n a b) : 2 ≤ b := by
  have := h.ha
  have := h.hab
  omega

theorem Near.hn {n a b : ℕ} (h : Near n a b) : 0 < n := by
  have := h.hb
  have := h.hbn
  omega

def LogBound : Prop :=
  ∃ K : ℝ, ∀ n a b : ℕ, Near n a b → Real.log n ≤ K * Real.log b

end Gap364
