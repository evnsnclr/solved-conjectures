import RankValuation
import RankTaylor

/-!
From the abstract finite-rank valuation theorem to the lower degree
bound over an ordered DC field. The ambient exponential is used only
to produce Taylor witnesses in the prescribed intermediate field.
-/
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] [L.Structure N]

theorem valuation_taylor (K : IntermediateField M N) (ha : Agrees N) (dc : DC N)
    (he : ExpLaws (E : N → N)) {x y : K} (hx : Tiny M (K.val x))
    (hy : K.val y = E (K.val x)) :
    Level.Taylor (ring K).valuation x y := by
  have hx' : |K.val x| ≤ 1 := by simpa using (hx 1 one_pos).le
  have bounded (u : N) (hu : |u| ≤ 1) : Hull M (E u) := by
    refine ⟨4, ?_⟩
    rw [abs_of_pos (he.pos u), map_ofNat]
    exact (he.inc.monotone ((le_abs_self _).trans hu)).trans he.at_one
  constructor
  · apply valuation_eq_one K
    · intro h
      have hne := (he.pos (K.val x)).ne'
      apply hne
      rw [← hy, h, map_zero]
    · rw [hy]
      exact bounded _ hx'
    · rw [hy, ← he.inverse]
      exact bounded _ (by rwa [abs_neg])
  · intro n
    rw [← map_pow]
    apply valuation_le_of_scale K
    rw [map_sub, hy, map_sum, map_pow, abs_pow]
    simp only [map_div₀, map_pow, map_natCast]
    exact taylor_bound ha dc he n (K.val x) hx'

theorem lower_of_finite (bound : Level.FiniteBound) (ha : Agrees N) (dc : DC N) :
    LowerBound M N E := by
  intro he hf K _ ι κ _ _ a t haK heaK hsmall hind htK htne hsep
  let A (i : ι) : K := ⟨a i, haK i⟩
  let T (j : κ) : K := ⟨t j, htK j⟩
  have hA (c : ι → ℤ) : K.val (∑ i, c i • A i) = lin a c := by
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  have hT (c : κ → ℤ) : K.val (∏ j, T j ^ c j) = ∏ j, t j ^ c j := by
    rw [map_prod]
    simp only [map_zpow₀]
    rfl
  refine bound (ring K) (valuation_base K hf) (trdeg_lt_aleph0 M K) A T ?_ ?_ ?_ ?_
  · intro c hc
    apply hind c
    change lin a c = 0
    rw [← hA, hc, map_zero]
  · intro c
    have hs : Tiny M (K.val (∑ i, c i • A i)) := by
      rw [hA]
      exact tiny_lin hf hsmall c
    refine ⟨valuation_tiny K hf hs, ⟨E (lin a c), exp_lin_mem he K heaK c⟩,
      valuation_taylor K ha dc he hs ?_⟩
    rw [hA]
    rfl
  · intro j h
    exact htne j ((congrArg K.val h).trans (map_zero K.val))
  · intro c hc
    apply hsep c
    · rw [← hT, ← valuation_le_one K]
      exact hc.le
    · rw [← hT]
      exact valuation_inverse_bound K hc

end TarskiDC.Rank
#print axioms TarskiDC.Rank.valuation_taylor
#print axioms TarskiDC.Rank.lower_of_finite
