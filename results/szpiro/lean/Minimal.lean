import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local bounds for the integral invariants

Apply the short-form minimality test (compare Husemöller, *Elliptic Curves*,
2nd ed., §5.2, proof of Proposition 2.5) with a single scaling that handles
both 2 and 3. Shortening takes place over the fraction field.
-/

namespace Szpiro

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- A change with integral output starting at a minimal model must have integral
reciprocal scale, since otherwise it strictly increases the multiplicative valuation. -/
private theorem lift_scale {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)
    (hm : E.IsMinimal R) (hΔ : E.Δ ≠ 0) (C : VariableChange K)
    (hi : (C • E).IsIntegral R) :
    ∃ b : R, algebraMap R K b = ↑C.u⁻¹ := by
  apply exists_lift_of_le_one
  by_contra! h
  have hlt : valuation_Δ_aux R ((1 : VariableChange K) • E) < valuation_Δ_aux R (C • E) := by
    rw [one_smul, ← Subtype.coe_lt_coe, valuation_Δ_aux_eq_of_isIntegral,
      valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow]
    exact lt_mul_of_one_lt_left ((Valuation.pos_iff _).mpr hΔ)
      (one_lt_pow₀ h (by decide))
  exact hlt.not_ge (hm.val_Δ_maximal.2 hi hlt.le)

/-- If `t⁴ ∣ c₄` and `t⁶ ∣ c₆` then the short equation obtained with scale `t/6`
has coefficients `−27 a` and `−54 b`, where `a,b` are the two quotients. -/
private theorem short_integral (R : Type*) [CommRing R] {K : Type*} [Field K]
    [CharZero K] [Algebra R K] (E : WeierstrassCurve K) (t : K) (ht : t ≠ 0)
    (a b : ℤ) (h₄ : E.c₄ = t ^ 4 * a) (h₆ : E.c₆ = t ^ 6 * b) :
    ∃ C : VariableChange K, (C • E).IsIntegral R ∧ (↑C.u⁻¹ : K) = 6 / t := by
  let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  let D : VariableChange K := ⟨Units.mk0 (t / 6) (div_ne_zero ht (by norm_num)), 0, 0, 0⟩
  let C := D * E.toShortNF
  have hu : (↑C.u⁻¹ : K) = 6 / t := by
    rw [Units.val_inv_eq_inv_val]
    change (t / 6 * (1 * 1) : K)⁻¹ = 6 / t
    rw [one_mul, mul_one, inv_div]
  have hs : (C • E).IsShortNF := by
    unfold C
    rw [mul_smul]
    constructor <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, D]
  refine ⟨C, isIntegral_of_exists_lift R ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩ ?_ ?_, hu⟩
  · refine ⟨-27 * (a : R), ?_⟩
    apply mul_left_cancel₀ (show (-48 : K) ≠ 0 by norm_num)
    rw [← c₄_of_isShortNF, variableChange_c₄, hu, h₄, div_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ ht), map_mul, map_neg, map_ofNat, map_intCast]
    ring
  · refine ⟨-54 * (b : R), ?_⟩
    apply mul_left_cancel₀ (show (-864 : K) ≠ 0 by norm_num)
    rw [← c₆_of_isShortNF, variableChange_c₆, hu, h₆, div_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ ht), map_mul, map_neg, map_ofNat, map_intCast]
    ring

/-- For primes at least five use `k = 1`. At 2 and 3, `k = 2` suffices.
Either invariant may vanish. -/
theorem minimal_obstruction (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0)
    (hm : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) (k : ℕ) (hk : ¬ p ^ k ∣ 6) :
    ¬ (p ^ (4 * k) ∣ W.c₄.natAbs ∧ p ^ (6 * k) ∣ W.c₆.natAbs) := by
  rintro ⟨h₄, h₆⟩
  rw [Nat.mul_comm, pow_mul, ← Int.natCast_dvd, Int.natCast_pow] at h₄ h₆
  obtain ⟨a, ha⟩ := h₄
  obtain ⟨b, hb⟩ := h₆
  let E := W.map (algebraMap ℤ ℚ_[p])
  have ht : ((p ^ k : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
  obtain ⟨C, hi, hu⟩ := short_integral ℤ_[p] E _ ht a b
    (by simp [E, ha])
    (by simp [E, hb])
  have hd : E.Δ ≠ 0 := by
    unfold E
    rw [map_Δ]
    exact Int.cast_ne_zero.mpr hΔ
  obtain ⟨r, hr⟩ := lift_scale E hm hd C hi
  rw [hu] at hr
  -- Integrality of 6 / p^k forces divisibility in ℤ_[p], hence also in ℤ.
  apply hk
  rw [← Int.natCast_dvd_natCast, Int.natCast_pow, ← PadicInt.pow_p_dvd_int_iff]
  refine ⟨r, IsFractionRing.injective ℤ_[p] ℚ_[p] ?_⟩
  rw [map_mul, hr, map_pow, map_natCast, map_intCast, Int.cast_natCast,
    ← Nat.cast_pow, mul_div_cancel₀ _ ht]
  norm_num

/-- A prime dividing `c₄` cannot meet the multiplicative reduction criterion. -/
theorem not_mult (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (hp : p ∣ W.c₄.natAbs) :
    ¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] := by
  intro hm
  have hv := hm.multiplicativeReduction
  rw [map_c₄] at hv
  have h : (valuation ℚ_[p] (maximalIdeal ℤ_[p]))
      (algebraMap ℤ_[p] ℚ_[p] (W.c₄ : ℤ_[p])) = 1 := by
    rw [map_intCast]
    exact hv
  apply (valuation_eq_one_iff_notMem _).mp h
  change (W.c₄ : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]
  rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_int_lt_one_iff_dvd,
    Int.natCast_dvd]

end Szpiro
