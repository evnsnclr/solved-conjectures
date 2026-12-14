import OAI.NumberTheory.ABC.Main
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Applying abc to sums with a common factor

The imported theorem is OpenAI's `abc.variants.lt_constant_mul`, in the
Formal Conjectures formulation with a set of three pairwise coprime naturals.
The argument below allows nonprimitive input and all three orders of summation.
-/

namespace Szpiro

open OAI.NumberTheory.ABC

private theorem coprime_sum {a b : ℕ} (h : a.Coprime b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have h₁ : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr h
  have h₂ : b.Coprime (a + b) := Nat.coprime_add_self_right.mpr h.symm
  refine Set.pairwise_insert.mpr ⟨Set.pairwise_pair.mpr (fun _ => ⟨h₂, h₂.symm⟩), ?_⟩
  intro n hn _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl
  · exact ⟨h, h.symm⟩
  · exact ⟨h₁, h₁.symm⟩

/-- Use one positive constant for all positive sums. The primitive product
divides the original product. Rescaling its height costs one factor of `g`,
which fits within `g^(1+δ)`. -/
private theorem sum_bound (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ A B D : ℕ, 0 < A → 0 < B → A + B = D →
      ∃ g m : ℕ, 0 < g ∧ g ∣ A ∧ g ∣ B ∧ g ∣ D ∧ m ∣ A * B * D ∧
        (D : ℝ) ≤ K * ((g * radical m : ℕ) : ℝ) ^ (1 + δ) := by
  obtain ⟨K₀, h₀⟩ := abc.variants.lt_constant_mul δ hd
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro A B D hA hB hsum
  let g := Nat.gcd A B
  let a := A / g
  let b := B / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hga : g ∣ A := Nat.gcd_dvd_left _ _
  have hgb : g ∣ B := Nat.gcd_dvd_right _ _
  have hA' : g * a = A := Nat.mul_div_cancel' hga
  have hB' : g * b = B := Nat.mul_div_cancel' hgb
  have hD' : g * (a + b) = D := by rw [mul_add, hA', hB', hsum]
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hA hga) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hB hgb) hg
  have hp : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  let m := a * b * (a + b)
  have hm : m ∣ A * B * D := by
    refine mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hga) (Nat.div_dvd_of_dvd hgb)) ?_
    rw [← hD']
    exact dvd_mul_left _ _
  refine ⟨g, m, hg, hga, hgb, ⟨a + b, hD'.symm⟩, hm, ?_⟩
  have hprim : ((a + b : ℕ) : ℝ) ≤ K * (radical m : ℝ) ^ (1 + δ) :=
    (h₀ a b (a + b) ha hb (Nat.add_pos_left ha b) (coprime_sum hp) rfl).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hg' : (g : ℝ) ≤ (g : ℝ) ^ (1 + δ) := by
    have h1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr hg
    exact (Real.rpow_one (g : ℝ)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le h1 (le_add_of_nonneg_right hd.le))
  rw [← hD', Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_left_comm K]
  exact mul_le_mul hg' hprim (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For any order of the three positive terms, bound the largest using a common
divisor and the radical of a divisor of the product. -/
theorem triple (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ A B D : ℕ, 0 < A → 0 < B → 0 < D →
      (A + B = D ∨ A + D = B ∨ B + D = A) →
      ∃ g m : ℕ, 0 < g ∧ g ∣ A ∧ g ∣ B ∧ g ∣ D ∧ m ∣ A * B * D ∧
        ((max (max A B) D : ℕ) : ℝ) ≤
          K * ((g * OAI.NumberTheory.ABC.radical m : ℕ) : ℝ) ^ (1 + δ) := by
  obtain ⟨K, hK, bound⟩ := sum_bound δ hd
  refine ⟨K, hK, ?_⟩
  intro A B D hA hB hD hs
  rcases hs with h | h | h
  · rw [show max (max A B) D = D by omega]
    exact bound A B D hA hB h
  · obtain ⟨g, m, hg, ga, gd, gb, hm, hmax⟩ := bound A D B hA hD h
    rw [show max (max A B) D = B by omega, mul_right_comm A B D]
    exact ⟨g, m, hg, ga, gb, gd, hm, hmax⟩
  · obtain ⟨g, m, hg, gb, gd, ga, hm, hmax⟩ := bound B D A hB hD h
    rw [show max (max A B) D = A by omega, mul_assoc A B D, mul_comm A (B * D)]
    exact ⟨g, m, hg, ga, gb, gd, hm, hmax⟩

end Szpiro
