import RankData

/-! The valuation inequality for arbitrary finite transcendence degree fields. -/
noncomputable section
namespace TarskiDC.Level
open Cardinal

def FiniteBound : Prop :=
  ∀ {M K : Type} [Field M] [Field K] [CharZero M] [CharZero K] [Algebra M K]
    (V : ValuationSubring K), Base M V.valuation → Algebra.trdeg M K < ℵ₀ →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → K) (t : κ → K),
    (∀ m : ι → ℤ, (∑ i, m i • a i) = 0 → ∀ i, m i = 0) →
    (∀ m : ι → ℤ, V.valuation (∑ i, m i • a i) < 1 ∧
      ∃ y, Taylor V.valuation (∑ i, m i • a i) y) →
    (∀ j, t j ≠ 0) →
    (∀ m : κ → ℤ, V.valuation (∏ j, t j ^ m j) = 1 → ∀ j, m j = 0) →
    (↑(Fintype.card ι + Fintype.card κ) : Cardinal) ≤ Algebra.trdeg M K

end TarskiDC.Level
