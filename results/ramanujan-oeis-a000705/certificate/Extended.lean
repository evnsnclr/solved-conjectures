import Entry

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
