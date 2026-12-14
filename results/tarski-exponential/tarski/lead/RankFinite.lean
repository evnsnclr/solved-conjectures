import RankTower
import ExtendValuation
import FiniteLevel

/-! Lift to an algebraic closure and apply the finite-level induction. -/
noncomputable section
namespace TarskiDC.Level
open Cardinal
variable {K L ι : Type} [Field K] [Field L] [Fintype ι]
    {V : ValuationSubring K} {W : ValuationSubring L} {i : K →+* L}

def lift_inputs (he : V.valuation.IsEquiv (W.valuation.comap i))
    (a : ι → K) (hlin : ∀ m : ι → ℤ, (∑ j, m j • a j) = 0 → ∀ j, m j = 0)
    (ht : ∀ m : ι → ℤ, V.valuation (∑ j, m j • a j) < 1 ∧
      ∃ y, Taylor V.valuation (∑ j, m j • a j) y) :
    Inputs W.valuation (ι → ℤ) where
  x := i.toAddMonoidHom.toIntLinearMap.comp (Fintype.linearCombination ℤ a)
  inj := by
    intro b c heq
    have hbc : Fintype.linearCombination ℤ a b = Fintype.linearCombination ℤ a c :=
      i.injective heq
    have hz : Fintype.linearCombination ℤ a (b-c) = 0 := by rw [map_sub, hbc, sub_self]
    exact sub_eq_zero.mp (funext (hlin _ hz))
  small m := he.lt_one_iff_lt_one.mp (ht m).1
  exp m := by
    obtain ⟨y,hy⟩ := (ht m).2
    exact ⟨i y,hy.lift_field he⟩

def lift_values (he : V.valuation.IsEquiv (W.valuation.comap i))
    (t : ι → K) (hn : ∀ j, t j ≠ 0)
    (hi : ∀ m : ι → ℤ, V.valuation (∏ j, t j ^ m j) = 1 → ∀ j, m j = 0) :
    Values W.valuation (ι → ℤ) where
  t := {
    toFun := fun m => i (∏ j, t j ^ m j)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro m n
      rw [← map_mul,← Finset.prod_mul_distrib]
      refine congrArg i (Finset.prod_congr rfl fun j _ => ?_)
      exact zpow_add₀ (hn j) _ _ }
  sep m hm := funext (hi m (he.eq_one_iff_eq_one.mpr hm))

theorem finite_of_one (hb : RankOneBound) : FiniteBound := by
  intro M K _ _ _ _ _ V h hf ι κ _ _ a t hlin ht hn hi
  obtain ⟨W,he⟩ := extend_valuation V (algebraMap K (AlgebraicClosure K))
  have hg : Base M W.valuation := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply M K (AlgebraicClosure K)]
    exact he.eq_one_iff_eq_one.mp (h c hc)
  have hd : Algebra.trdeg M (AlgebraicClosure K) = Algebra.trdeg M K := by
    rw [← trdeg_add_eq (A := AlgebraicClosure K) M K,trdeg_eq_zero (R := K)
      (A := AlgebraicClosure K),add_zero]
  have hfull := rank_tower hb M _ hf hd W hg (lift_inputs he a hlin ht)
    (lift_values he t hn hi)
  rwa [rank_fun',rank_fun',← Nat.cast_add,hd] at hfull

end TarskiDC.Level
#print axioms TarskiDC.Level.finite_of_one
