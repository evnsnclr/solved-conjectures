import AxAlgebraic
import AxApprox

namespace TarskiAx
variable {ι τ C K Γ : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]

/-- Rank-one lower bound for infinitesimal pairs satisfying every Taylor
estimate. The values of the extra parameters need only be independent. -/
theorem rank_one [IsAlgClosed K] (v : Valuation K Γ) (hsurj : Function.Surjective v)
    (hunit : ∀ a : C, a ≠ 0 → v (algebraMap C K a) = 1)
    (hres : ∀ z : K, v z ≤ 1 → ∃ a : C, v (z - algebraMap C K a) < 1)
    (harch : ∀ z w : K, 1 < v z → ∃ n : ℕ, v w < v z ^ n)
    (x y : ι → K) (t : τ → K)
    (hx : ∀ i, v (x i) < 1)
    (hy : ∀ i, v (y i) = 1)
    (htaylor : ∀ i (n : ℕ), v (y i - ∑ k ∈ Finset.range (n+1),
      x i ^ k / (k.factorial : K)) ≤ v (x i) ^ (n+1))
    (hlin : ∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0)
    (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0) :
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K := by
  have H := scale_of_surj hsurj hunit hres harch
  exact rank_of_approx H (approximate_euler H) x y t hx hy htaylor hlin ht hind

end TarskiAx

#print axioms TarskiAx.rank_one
#print TarskiAx.rank_one
