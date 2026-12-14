import Mathlib

-- Adapted for private composition from lefttosolve2/open-math-agents efd9f219734fd1719e0741ccba32058836d4cb1f.
-- Statement by @Dugongue and R1 by @julianibarz. No proof declarations.
namespace OMA.S_mo_281938

def IsSHC (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k < n → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε) ∧
    (n < k → (k.divisors.card : ℝ) / (k : ℝ) ^ ε < (n.divisors.card : ℝ) / (n : ℝ) ^ ε)

end OMA.S_mo_281938

open OMA.S_mo_281938

def Reference.root : Prop :=
  ∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Nat.nth IsSHC (j + 1) = p * Nat.nth IsSHC j

def Reference.h1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, OMA.S_mo_281938.IsSHC n ∧
    ∀ p : ℕ, p.Prime → n.factorization p = Nat.floor (1 / ((p : ℝ) ^ ε - 1))

def Reference.h2 : Prop :=
  ∀ n : ℕ, OMA.S_mo_281938.IsSHC n → ∃ ε : ℝ, 0 < ε ∧
    ∀ p : ℕ, p.Prime → n.factorization p = Nat.floor (1 / ((p : ℝ) ^ ε - 1))

def Reference.h3 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

def Reference.primePowers : Prop :=
    ∀ (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂),
    ∃ k : ℤ, x = k

def Reference.four : Prop :=
    ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y),
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

-- Mutation controls only. None is asserted.
def Reference.badIndex : Prop :=
  ∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Nat.nth IsSHC (j + 2) = p * Nat.nth IsSHC j

def Reference.badPrime : Prop :=
  ∀ j : ℕ, ∃ p : ℕ, 1 ≤ p ∧ Nat.nth IsSHC (j + 1) = p * Nat.nth IsSHC j

def Reference.badTie (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k < n → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε) ∧
    (n < k → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε)

def Reference.badDistinct : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p = q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)
