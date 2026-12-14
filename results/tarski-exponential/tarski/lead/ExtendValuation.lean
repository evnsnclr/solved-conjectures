import RankData

/-! Extend a valuation to an arbitrary field extension using domination
of the image local ring. The two valuations agree up to equivalence. -/
noncomputable section
namespace TarskiDC.Level
variable {K L : Type} [Field K] [Field L]

theorem extend_valuation (V : ValuationSubring K) (i : K →+* L) :
    ∃ W : ValuationSubring L, V.valuation.IsEquiv (W.valuation.comap i) := by
  let f := i.comp (algebraMap V K)
  obtain ⟨W,h,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  have hw (a : V) : i (a : K) ∈ W := h a
  have hu (a : V) (he : W.valuation (i (a : K)) = 1) :
      V.valuation (a : K) = 1 := by
    apply (V.valuation_eq_one_iff a).mp
    apply IsUnit.of_map (f.codRestrict W.toSubring h)
    exact (W.valuation_eq_one_iff ⟨_,hw a⟩).mpr he
  refine ⟨W,Valuation.isEquiv_of_val_le_one ?_⟩
  intro x
  rw [V.valuation_le_one_iff,Valuation.comap_apply,W.valuation_le_one_iff]
  refine ⟨fun hx => hw ⟨x,hx⟩,fun hx => ?_⟩
  by_contra hn
  have hi := (V.mem_or_inv_mem x).resolve_left hn
  have hv : 1 < V.valuation x := lt_of_not_ge (fun he => hn (V.mem_of_valuation_le_one _ he))
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  apply ((V.valuation.one_lt_val_iff hx0).mp hv).ne
  apply hu ⟨_,hi⟩
  refine le_antisymm ((W.valuation_le_one_iff _).mpr (hw ⟨_,hi⟩)) ?_
  change 1 ≤ W.valuation (i x⁻¹)
  rw [map_inv₀,W.valuation.one_le_val_iff (inv_ne_zero ((map_ne_zero i).mpr hx0)),
    inv_inv,W.valuation_le_one_iff]
  exact hx

theorem Taylor.lift_field {V : ValuationSubring K} {W : ValuationSubring L}
    {i : K →+* L} (he : V.valuation.IsEquiv (W.valuation.comap i))
    {x y : K} (h : Taylor V.valuation x y) : Taylor W.valuation (i x) (i y) := by
  refine ⟨he.eq_one_iff_eq_one.mp h.1,fun n => ?_⟩
  have hr := h.2 n
  rw [← map_pow] at hr
  have ht := (he _ _).mp hr
  simpa only [Valuation.comap_apply,map_sub,map_sum,map_div₀,map_pow,map_natCast] using ht

end TarskiDC.Level
#print axioms TarskiDC.Level.extend_valuation
