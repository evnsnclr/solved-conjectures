import Mathlib
import Growth

/-!
A relative convex hull and the lower bound required by the regular-root
argument. The lower bound is stated on finite families. Multiplicative
independence modulo units gives a lower bound on the rational rank of the
value group, so a choice of an ambient value group is unnecessary here.
-/
noncomputable section
namespace TarskiDC.Rank

def Hull (M : Type) [Field M] {N : Type} [Field N] [LinearOrder N] [Algebra M N]
    (x : N) : Prop := ∃ a : M, |x| ≤ algebraMap M N a

def Tiny (M : Type) [Field M] [LinearOrder M] {N : Type} [Field N] [LinearOrder N]
    [Algebra M N] (x : N) : Prop := ∀ a : M, 0 < a → |x| < algebraMap M N a

/-- The lower transcendence bound for a finite extension in transcendence
degree, with an additive family of infinitesimal exponential inputs and
a second family representing independent values. -/
def LowerBound (M N : Type) [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] (e : N → N) : Prop :=
  ExpLaws e → StrictMono (algebraMap M N) →
  ∀ (K : IntermediateField M N) [Algebra.EssFiniteType M K]
    (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → N) (t : κ → N),
    (∀ i, a i ∈ K) → (∀ i, e (a i) ∈ K) → (∀ i, Tiny M (a i)) →
    (∀ c : ι → ℤ, (∑ i, c i • a i) = 0 → ∀ i, c i = 0) →
    (∀ j, t j ∈ K) → (∀ j, t j ≠ 0) →
    (∀ c : κ → ℤ, Hull M (∏ j, t j ^ c j) →
      Hull M (∏ j, t j ^ c j)⁻¹ → ∀ j, c j = 0) →
    (↑(Fintype.card ι + Fintype.card κ : ℕ) : Cardinal) ≤ Algebra.trdeg M K

end TarskiDC.Rank
