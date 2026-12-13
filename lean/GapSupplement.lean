import GapTransfer
import GapSimple
import GapWitness
import GapConsequences

/-!
The common bound interpreted in four different conventions.
Includes two checks on its scope, a necessary upper bound on any
all-index exponent and the finite consequence for consecutive triples.
No linear-forms theorem is needed in this file.
-/

namespace Gap364

def ExponentCeiling : Prop :=
  (∀ c : ℝ, 0 < c →
    (∀ k : ℕ, Nat.nth Nat.Powerful (k+2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c) →
    c < Real.log 242 / Real.log 105879134691) ∧
    Real.log 242 / Real.log 105879134691 < (13 : ℝ) / 60

theorem ceiling : ExponentCeiling :=
  ⟨fun _ hc hg => witness_exponent hc hg, witness_log_lt⟩

def FiniteConsecutive : Prop :=
  {n : ℕ | n.Powerful ∧ (n+1).Powerful ∧ (n+2).Powerful}.Finite

theorem consequences (h : LogBound) :
    PositiveStrong ∧ SimpleBound ∧ ExponentCeiling ∧ FiniteConsecutive :=
  ⟨strong_iff_positive.mp (finish h), logBound_iff_simpleBound.mp h, ceiling,
    consecutive_finite (finish h)⟩

end Gap364

#print axioms Gap364.ceiling
#print axioms Gap364.consequences
