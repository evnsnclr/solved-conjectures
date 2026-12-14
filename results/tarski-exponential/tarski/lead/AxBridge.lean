import AxValued
import RankTower

namespace TarskiDC.Level

theorem closed_rank_one : RankOneBound := by
  intro ι τ C K Γ _ _ _ _ _ _ _ _ _ v hs h ht x y t hx hy
  exact TarskiAx.rank_one v hs h.1 h.2 ht x y t hx
    (fun i => (hy i).1) (fun i => (hy i).2)

open Cardinal in
theorem closed_rank_tower (M : Type) [Field M] [CharZero M]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra M K]
    (hf : Algebra.trdeg M K < ℵ₀)
    (V : ValuationSubring K) (h : Base M V.valuation)
    {A T : Type} [AddCommGroup A] [AddCommGroup T]
    [Module.Finite ℤ A] [Module.Finite ℤ T]
    (u : Inputs V.valuation A) (t : Values V.valuation T) :
    Module.rank ℤ A + Module.rank ℤ T ≤ Algebra.trdeg M K :=
  rank_tower closed_rank_one M _ hf rfl V h u t

end TarskiDC.Level
#print axioms TarskiDC.Level.closed_rank_tower
