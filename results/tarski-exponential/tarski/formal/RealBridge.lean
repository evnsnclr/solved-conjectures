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
/- From google-deepmind/formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
   FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem.lean, lines 79–105,
   omitting the category metadata. Imports narrowed for Lean 4.34.1. -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace TarskiExponentialFunctionProblem

/-- The real version of Schanuel's conjecture: if $x_1, \ldots, x_n$ are real numbers that are
linearly independent over $\mathbb{Q}$, then the field
$\mathbb{Q}(x_1, \ldots, x_n, e^{x_1}, \ldots, e^{x_n})$ has transcendence degree at least $n$
over $\mathbb{Q}$.

It is the special case of real arguments of Schanuel's conjecture, which is stated for complex
numbers as `Schanuel.schanuel_conjecture`. -/
def RealSchanuelConjecture : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    n ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Real.exp ∘ x)))

/-- Schanuel's conjecture for complex numbers, as stated in `Schanuel.schanuel_conjecture`,
implies its real version. -/
theorem realSchanuelConjecture_of_schanuelConjecture
    (h : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      n ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :
    RealSchanuelConjecture := by
  intro n x hx
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  have hz := h n (f ∘ x) (hx.map' f.toLinearMap (LinearMap.ker_eq_bot.2 Complex.ofReal_injective))
  have hexp : Complex.exp ∘ f ∘ x = f ∘ Real.exp ∘ x :=
    funext fun i => (Complex.ofReal_exp (x i)).symm
  rw [hexp, Set.range_comp, Set.range_comp, ← Set.image_union,
    ← IntermediateField.adjoin_map] at hz
  exact hz.trans_eq (IntermediateField.equivMap _ f).trdeg_eq.symm

#print axioms realSchanuelConjecture_of_schanuelConjecture
end TarskiExponentialFunctionProblem
