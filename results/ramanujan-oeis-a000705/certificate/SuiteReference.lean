import Mathlib

/-! Reference modules concatenated within a fresh namespace.
This diagnostic retains Expected.initial with its original extracted proof.
Only import lines have been removed. The earlier source comments are historical. -/

namespace Transcription


/-!
# A000705: ratios of consecutive superior highly composite numbers

Source: https://oeis.org/A000705
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Ramanujan asserted (listed in A000705) that the ratio of consecutive superior highly composite
numbers is always prime; the argument depends on an unproved transcendence statement.

Conventions:
* `n ≥ 1` is superior highly composite if for some `ε > 0`, `d(n)/n^ε ≥ d(k)/k^ε` for every
  `k ≥ 1`, where `d` is the number of divisors (Ramanujan's definition, as in A002201).
* Consecutive: `m < n` both superior highly composite with none strictly between. The ratio is
  prime means `n = p m` for a prime `p`.
-/

namespace OMA.S_oeis_a000705

/-- Superior highly composite numbers. -/
def IsSHC (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

def expected : Prop :=
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m

def noAdjacency : Prop :=
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → 
      ∃ p : ℕ, p.Prime ∧ n = p * m

def differentTieRule (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε < (n.divisors.card : ℝ) / (n : ℝ) ^ ε

def wrongOrder : Prop :=
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ m = p * n

end OMA.S_oeis_a000705

def ExpectedH1 : Prop :=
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

def ExpectedH2 : Prop :=
∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

def RestrictedH2 : Prop :=
∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)


/-! Pure statement types for correspondence checks, without problem or challenge placeholders. -/

def DeepReference.root : Prop :=
    ∀ (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂),
    ∃ k : ℤ, x = k

def DeepReference.four : Prop :=
    ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y),
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

def DeepReference.badRoot : Prop :=
    ∀ (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p = q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂),
    ∃ k : ℤ, x = k

def DeepReference.badFour : Prop :=
    ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y),
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y i))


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


/-!
Supplementary proposition references. Independent of the OEIS proofs, the AE
theorem and the OpenAI library. Offset and interval controls are deliberately wrong.
-/
namespace OEIS705

noncomputable def cut (m n : ℕ) : ℝ :=
  (Real.log (n.divisors.card : ℝ) - Real.log (m.divisors.card : ℝ)) /
    (Real.log (n : ℝ) - Real.log (m : ℝ))

noncomputable def crossing (j : ℕ) : ℝ := cut (productAt j) (productAt (j + 1))

noncomputable def visits (p n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => factor (k + 1) = p).card

end OEIS705

open OEIS705
namespace Expected

def windows : Prop :=
  ∀ j : ℕ, 0 < crossing (j + 1) ∧ crossing (j + 1) < crossing j ∧
    ∀ s : ℝ, (Wins s (productAt (j + 1)) ↔ crossing (j + 1) ≤ s ∧ s ≤ crossing j) ∧
      ((Wins s (productAt (j + 1)) ∧
        ∀ x, productAt (j + 1) < x → score s x < score s (productAt (j + 1))) ↔
        crossing (j + 1) < s ∧ s ≤ crossing j) ∧
      ((Wins s (productAt (j + 1)) ∧
        ∀ x, 1 ≤ x → x ≠ productAt (j + 1) → score s x < score s (productAt (j + 1))) ↔
        crossing (j + 1) < s ∧ s < crossing j)

def initial : Prop := crossing 0 = 1 ∧ ¬ Wins 2 2

def tieSwapped : Prop :=
  ∀ j : ℕ, 0 < crossing (j + 1) ∧ crossing (j + 1) < crossing j ∧
    ∀ s : ℝ, (Wins s (productAt (j + 1)) ↔ crossing (j + 1) ≤ s ∧ s ≤ crossing j) ∧
      ((Wins s (productAt (j + 1)) ∧
        ∀ x, productAt (j + 1) < x → score s x < score s (productAt (j + 1))) ↔
        crossing (j + 1) ≤ s ∧ s < crossing j) ∧
      ((Wins s (productAt (j + 1)) ∧
        ∀ x, 1 ≤ x → x ≠ productAt (j + 1) → score s x < score s (productAt (j + 1))) ↔
        crossing (j + 1) < s ∧ s < crossing j)

def valuation : Prop := ∀ b j : ℕ, (productAt j).factorization b = visits b j

def enumeration : Prop :=
  StrictAnti crossing ∧
    (∀ j : ℕ, 0 < crossing j ∧ ∀ q k : ℕ, factor (j + 1) = q → visits q j + 1 = k →
      (q : ℝ) ^ crossing j = ((k : ℝ) + 1) / (k : ℝ)) ∧
    ∀ q k : ℕ, q.Prime → 0 < k → ∃! j : ℕ, factor (j + 1) = q ∧ visits q j + 1 = k

noncomputable def wrongCount (p n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => factor (k + 1) = p).card
end Expected


/-!
Supplementary references for all remaining entry points of the 19-theorem export.
These are propositions, with no proofs or assumptions drawn from the proof environment.
-/

open OMA.S_oeis_a000705 OEIS705
namespace Expected

def singleton : Prop := IsSHC 1
def double : Prop := IsSHC 2

def attaining : Prop :=
  ∀ t : ℝ, 0 < t → ∃ x : ℕ, 1 ≤ x ∧
    (∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) / (m : ℝ) ^ t ≤ (x.divisors.card : ℝ) / (x : ℝ) ^ t) ∧
    ∀ p : ℕ, p.Prime → x.factorization p = Nat.floor (1 / ((p : ℝ) ^ t - 1))

def joint : Prop :=
  ∀ {x y : ℕ} {t : ℝ}, 0 < t → 1 ≤ x → x < y → Wins t x → Wins t y →
    ∃ p : ℕ, p.Prime ∧ y = p * x

def atMostTwo : Prop :=
  ∀ {x y z : ℕ} {t : ℝ}, 0 < t → 1 ≤ x → x < y → y < z →
    Wins t x → Wins t y → Wins t z → False

def atCrossing : Prop :=
  ∀ j : ℕ, 0 < crossing j ∧ Wins (crossing j) (productAt j) ∧
    Wins (crossing j) (productAt (j + 1))

end Expected

end Transcription
