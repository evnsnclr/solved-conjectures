import GapQuartic

/-!
The same family of positive shifts, without a powerfulness hypothesis.
We use the radical and coefficient height definitions from GapQuartic.
The parameter m > 0 allows the loss 1/m in the leading coefficient.
-/
namespace Gap364.Moving
open Quartic MvPolynomial

structure SmallGap (n a b : ℕ) : Prop where
  ha : 0 < a
  hab : a < b
  hbn : b ≤ n

theorem SmallGap.hb {n a b : ℕ} (h : SmallGap n a b) : 2 ≤ b := by
  have := h.ha
  have := h.hab
  omega

theorem SmallGap.hn {n a b : ℕ} (h : SmallGap n a b) : 0 < n := by
  have := h.hb
  have := h.hbn
  omega

noncomputable def excess (m n a b : ℕ) : ℝ :=
  (2 - 1 / (m : ℝ)) * Real.log n - count (n*(n+a)*(n+b))

def Generic (m : ℕ) : Prop :=
  ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
    ∃ C : ℝ, ∀ n a b : ℕ, SmallGap n a b →
      eval ![(n : ℚ), (a : ℚ), (b : ℚ)] P ≠ 0 →
      excess m n a b ≤ 5 * Real.log b + C

def Slopes (m : ℕ) : Prop :=
  ∀ r s : ℕ, 0 < r → r < s →
    ∃ (d : ℕ) (P : MvPolynomial (Fin 2) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ n t : ℕ, SmallGap n (r*t) (s*t) →
      eval ![(n : ℚ), (t : ℚ)] P ≠ 0 →
      excess m n (r*t) (s*t) ≤ 6 * Real.log ((s*t : ℕ) : ℝ) + C

def AllShifts (m : ℕ) : Prop :=
  ∃ K : ℝ, ∀ n a b : ℕ, SmallGap n a b → excess m n a b ≤ K * Real.log b

def MovingQuartic : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ n a b : ℕ, 0 < n → 0 < a → a < b →
    (2-η) * Real.log n ≤ count (n*(n+a)*(n+b)) + C * (1 + Real.log (size a b))

end Gap364.Moving
