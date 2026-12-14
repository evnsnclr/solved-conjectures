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

import Mathlib

/-! Literal reference types and two negative controls. -/

open EuclideanSpace

namespace ErdosUlamProblem

/-- A set of points of the plane has **pairwise rational distances** if the distance between any
two of its points is a rational number. -/
def PairwiseRationalDistances (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)

def expected : Prop :=
    ¬ (∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ PairwiseRationalDistances S)

def opposite : Prop :=
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ PairwiseRationalDistances S

def expanded : Prop :=
    ¬ (∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧
      ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ))

def squared : Prop :=
    ¬ (∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧
      ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q ^ 2 = (r : ℝ))

end ErdosUlamProblem
