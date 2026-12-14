import Extended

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
