import Exact
import DeepReference

/-! Formal descriptions for the source correspondence check only.
No new theorems. The sequence index in Prefix is shifted by one. -/

namespace OEIS705

def Member (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

def Largest (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k < n → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε) ∧
    (n < k → (k.divisors.card : ℝ) / (k : ℝ) ^ ε < (n.divisors.card : ℝ) / (n : ℝ) ^ ε)

noncomputable def productAt : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.nth Member j

noncomputable def factor (i : ℕ) : ℕ := productAt i / productAt (i - 1)

def Prefix (u : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, Nat.nth Member j = ∏ i ∈ Finset.range (j + 1), u i

noncomputable def score (t : ℝ) (n : ℕ) : ℝ := (n.divisors.card : ℝ) / (n : ℝ) ^ t

def Wins (t : ℝ) (n : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → score t k ≤ score t n

end OEIS705

open OMA.S_oeis_a000705 OEIS705

namespace Expected

def member : Prop := ∀ n : ℕ, Member n ↔ 1 < n ∧ IsSHC n

def literal : Prop :=
  ∀ m n : ℕ, Member m → Member n → m < n → (∀ k, m < k → k < n → ¬ Member k) →
    ∃ p : ℕ, p.Prime ∧ n = p * m

def infinite : Prop := {n : ℕ | Member n}.Infinite

def first : Prop := factor 1 = 2

def product : Prop :=
  ∀ n : ℕ, 0 < n →
    (factor n).Prime ∧ Nat.nth Member (n - 1) = ∏ i ∈ Finset.range n, factor (i + 1)

def prefixResult : Prop :=
    (∃! u : ℕ → ℕ, Prefix u) ∧
    ∀ u : ℕ → ℕ, Prefix u → u 0 = 2 ∧ ∀ i, (u i).Prime

def historical : Prop := ∀ n : ℕ, IsSHC n ↔ Largest n

def boundary : Prop := Wins 1 1 ∧ Wins 1 2 ∧ score 1 1 = score 1 2

def shifted (u : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, Nat.nth Member j = ∏ i ∈ Finset.range j, u i

end Expected
