import Mathlib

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
