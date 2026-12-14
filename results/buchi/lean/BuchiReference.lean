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
import Mathlib.Data.Finset.Range

/- Independent reference for FormalConjectures/Wikipedia/Buchi.lean, lines 33–43
   at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The predicate and theorem
   type are transcribed in a fresh namespace. Only propositions are defined. -/
namespace BuchiReference

def IsBuchi (M : ℕ) : Prop :=
  ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

def Statement : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M

/-- Negative control for definitional comparison. The window now also includes index M. -/
def OffByOne : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ IsBuchi (M + 1)

/-- Negative control for the replacement of a uniform existential by a specific length. -/
def Fixed27 : Prop := IsBuchi 27

end BuchiReference
