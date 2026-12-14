import Reference

/-!
An arithmetic description of the pinned conductor on its intended domain.
This tests both branches of the reduction predicate at all prime divisors,
including the primes 2 and 3.
-/

namespace SzpiroReference

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve

private theorem is_nonunit {p : ℕ} [Fact p.Prime] (z : ℤ) :
    (z : ℤ_[p]) ∈ (maximalIdeal ℤ_[p]).asIdeal ↔ p ∣ z.natAbs := by
  change (z : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
    PadicInt.norm_int_lt_one_iff_dvd, Int.natCast_dvd]

theorem mult_iff (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hm : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) (hp : p ∣ W.Δ.natAbs) :
    (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] ↔ ¬ p ∣ W.c₄.natAbs := by
  have hv := (valuation_lt_one_iff_mem (K := ℚ_[p]) (maximalIdeal ℤ_[p]) (W.Δ : ℤ_[p])).mpr
    ((is_nonunit W.Δ).mpr hp)
  have hc := valuation_eq_one_iff_notMem (K := ℚ_[p]) (maximalIdeal ℤ_[p]) (r := (W.c₄ : ℤ_[p]))
  change valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (W.Δ : ℤ_[p])) < 1 at hv
  rw [map_intCast] at hv hc
  rw [hasMultiplicativeReduction_iff, map_Δ, map_c₄]
  exact ⟨fun h x => hc.mp h.2.2 ((is_nonunit W.c₄).mpr x),
    fun h => ⟨hm, hv, hc.mpr (fun x => h ((is_nonunit W.c₄).mp x))⟩⟩

theorem N_formula (W : WeierstrassCurve ℤ)
    (hm : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) :
    N W = ∏ p ∈ W.Δ.natAbs.primeFactors, if p ∣ W.c₄.natAbs then p ^ 2 else p := by
  unfold N
  apply Finset.prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have h := mult_iff W p (hm p) (Nat.dvd_of_mem_primeFactors hp)
  simp only [pp, ↓reduceDIte, h]
  by_cases hk : p ∣ W.c₄.natAbs <;> simp [hk]

end SzpiroReference

#print axioms SzpiroReference.N_formula
