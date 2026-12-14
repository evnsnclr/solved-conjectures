/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Büchi's problem from finitely many exceptional pairs

The definition and docstring of `IsBuchi` below are copied from The Formal
Conjectures Authors, `FormalConjectures/Wikipedia/Buchi.lean`, revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` of google-deepmind/formal-conjectures.
The finite-set argument uses the shifts proposed in the investigation brief.
-/

set_option autoImplicit false

namespace Buchi

/-- `IsBuchi M` asserts that whenever `M` consecutive values `(x + n)² + a` (for
`n = 0, …, M - 1`) are all perfect squares, then `a` must be `0`. -/
def IsBuchi (M : ℕ) : Prop :=
  ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

/-- Pairs `(x, a)` giving a nontrivial sequence of length `N`. -/
def badPairs (N : ℕ) : Set (ℤ × ℤ) :=
  {p | p.2 ≠ 0 ∧ ∀ n ∈ Finset.range N, IsSquare ((p.1 + (n : ℤ)) ^ 2 + p.2)}

/-- The exceptional pairs for the indices `0, …, 26`. -/
def B27 : Set (ℤ × ℤ) := badPairs 27

/-- Every translated window still has the same nonzero constant offset. -/
theorem mem_badPairs_shift {K N i : ℕ} {x a : ℤ} (h : (x, a) ∈ badPairs (K + N))
    (hi : i ≤ K) : (x + (i : ℤ), a) ∈ badPairs N := by
  refine ⟨h.1, ?_⟩
  intro n hn
  have hlt : i + n < K + N := Nat.add_lt_add_of_le_of_lt hi (Finset.mem_range.mp hn)
  simpa only [Int.natCast_add, Int.add_assoc] using h.2 (i + n) (Finset.mem_range.mpr hlt)

/-- If there are `K` exceptional pairs at length `N`, then length `K + N` works.
The `K + 1` starting points of its length-`N` windows are distinct. -/
theorem isBuchi_card_add {N : ℕ} (h : (badPairs N).Finite) :
    IsBuchi (h.toFinset.card + N) := by
  let K := h.toFinset.card
  intro x a hsq
  by_contra ha
  let shift (i : ℕ) : ℤ × ℤ := (x + (i : ℤ), a)
  have hinj : Function.Injective shift := by
    intro i j hij
    have hfirst : x + (i : ℤ) = x + (j : ℤ) := congrArg Prod.fst hij
    exact Int.ofNat_inj.mp (Int.add_left_cancel hfirst)
  have hcard : (Finset.range (K + 1)).card ≤ h.toFinset.card := by
    refine Finset.card_le_card_of_injOn shift ?_ hinj.injOn
    intro i hi
    have hiK : i ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact h.mem_toFinset.mpr (mem_badPairs_shift ⟨ha, hsq⟩ hiK)
  rw [Finset.card_range] at hcard
  exact Nat.not_succ_le_self K hcard

/-- Finiteness for any single positive window length suffices. -/
theorem of_finite_badPairs {N : ℕ} (hN : 1 ≤ N) (h : (badPairs N).Finite) :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  ⟨h.toFinset.card + N, hN.trans (Nat.le_add_left _ _), isBuchi_card_add h⟩

/-- The witness from finiteness is `#B27 + 27`. -/
theorem of_finite_B27 : B27.Finite → ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  of_finite_badPairs (N := 27) (by decide)

end Buchi
