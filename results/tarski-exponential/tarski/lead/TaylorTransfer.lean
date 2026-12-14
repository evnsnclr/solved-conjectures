import ResidueMap

/-!
Formal Taylor accuracy is inherited by coarser valuations and by the
remaining valuation on a coefficient field. Divisibility of the tail by
the next power descends through the residue map even if the input maps
to zero. No prior assertion about an exponential on the residue is needed.
-/
noncomputable section
namespace TarskiDC.Level
variable {K C : Type} [Field K] [Field C] [Algebra C K]
    {V W : ValuationSubring K}

abbrev lower (V : ValuationSubring K) (C : Type) [Field C] [Algebra C K] :=
  (V.valuation.comap (algebraMap C K)).valuationSubring

theorem lower_equiv : (V.valuation.comap (algebraMap C K)).IsEquiv (lower V C).valuation :=
  Valuation.isEquiv_valuation_valuationSubring _

theorem Taylor.coarsen {x y : K} (h : Taylor V.valuation x y) (hw : V ≤ W) :
    Taylor W.valuation x y := by
  refine ⟨coarsen_one hw h.1,fun n => ?_⟩
  rw [← map_pow]
  apply coarsen_le hw
  rw [map_pow]
  exact h.2 n

def series (h : Coeff C W.valuation) (x : W) (n : ℕ) : W :=
  ∑ i ∈ Finset.range (n+1), x ^ i * includeConst h ((i.factorial : C)⁻¹)

theorem series_up (h : Coeff C W.valuation) (x : W) (n : ℕ) :
    algebraMap W K (series h x n) =
      ∑ i ∈ Finset.range (n+1), (x : K) ^ i / (i.factorial : K) := by
  unfold series
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  change (x : K) ^ i * algebraMap C K ((i.factorial : C)⁻¹) = _
  rw [map_inv₀,map_natCast,div_eq_mul_inv]

theorem series_down (h : Coeff C W.valuation) (x : W) (n : ℕ) :
    project h (series h x n) =
      ∑ i ∈ Finset.range (n+1), (project h x) ^ i / (i.factorial : C) := by
  simp only [series,map_sum,map_mul,map_pow,project_const,div_eq_mul_inv]

theorem project_mono (h : Coeff C W.valuation) (hw : V ≤ W) (x y : W)
    (hle : V.valuation (x : K) ≤ V.valuation (y : K)) :
    (lower V C).valuation (project h x) ≤ (lower V C).valuation (project h y) := by
  obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp hle
  let b : W := ⟨a,hw a.property⟩
  have hb : b * y = x := Subtype.ext ha
  apply (lower_equiv _ _).mp
  rw [← hb,map_mul,map_mul]
  apply mul_le_of_le_one_left zero_le
  exact (project_le h hw b).trans (V.valuation_le_one a)

theorem project_small (h : Coeff C W.valuation) (hw : V ≤ W) (x : W)
    (hx : V.valuation (x : K) < 1) : (lower V C).valuation (project h x) < 1 := by
  apply lower_equiv.lt_one_iff_lt_one.mp
  exact (project_le h hw x).trans_lt hx

theorem project_unit (h : Coeff C W.valuation) (hw : V ≤ W) (x : W)
    (hx : V.valuation (x : K) = 1) : (lower V C).valuation (project h x) = 1 := by
  apply lower_equiv.eq_one_iff_eq_one.mp
  exact project_one h hw x hx

theorem Taylor.descend (h : Coeff C W.valuation) (hw : V ≤ W) {x y : W}
    (ht : Taylor V.valuation (x : K) (y : K)) :
    Taylor (lower V C).valuation (project h x) (project h y) := by
  refine ⟨project_unit h hw _ ht.1,fun n => ?_⟩
  have he : V.valuation (algebraMap W K (y-series h x n)) ≤
      V.valuation (algebraMap W K (x^(n+1))) := by
    rw [map_sub,series_up,map_pow,map_pow]
    exact ht.2 n
  have hl := project_mono h hw (y-series h x n) (x^(n+1)) he
  rwa [map_sub,series_down,map_pow,map_pow] at hl

end TarskiDC.Level
#print axioms TarskiDC.Level.Taylor.descend
