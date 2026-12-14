import Sequence

namespace OEIS705

/-- The OEIS description alone, with a(1) stored at index 0 of u.
No primality or divisibility assumptions are built into this predicate. -/
def Prefix (u : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, Nat.nth Member j = ∏ i ∈ Finset.range (j + 1), u i

theorem unique_factor {u : ℕ → ℕ} (hu : Prefix u) (i : ℕ) :
    u i = factor (i + 1) := by
  have hprod : ∀ k : ℕ, productAt k = ∏ j ∈ Finset.range k, u j := by
    rintro (_ | k)
    · simp [productAt]
    · exact hu k
  apply Nat.eq_of_mul_eq_mul_right (product_pos i)
  rw [← (factor_step i).2, hprod, hprod, Finset.prod_range_succ, mul_comm]

/-- The sequence given by the prefix-product description exists and is unique.
Every sequence satisfying just that description has only prime entries. -/
theorem prefix_characterization :
    (∃! u : ℕ → ℕ, Prefix u) ∧
    ∀ u : ℕ → ℕ, Prefix u → u 0 = 2 ∧ ∀ i, (u i).Prime := by
  constructor
  · refine ⟨fun i => factor (i + 1), fun j => ?_, fun u hu => funext (unique_factor hu)⟩
    exact product_formula (j + 1)
  · intro u hu
    exact ⟨(unique_factor hu 0).trans first_factor,
      fun i => (unique_factor hu i).symm ▸ (factor_step i).1⟩

end OEIS705
