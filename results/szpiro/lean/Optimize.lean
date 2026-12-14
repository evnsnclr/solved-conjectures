import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the abc exponent

This is the real-power step in the abc implication in Oesterlé's
Bourbaki exposé 694, §I.3, following Hindry.
-/

namespace Szpiro

/-- Choose the abc increment before receiving the constant. After bounding the
product of invariants by `H^(5/6)`, raise to the power `1 + (5/6)(6+ε)`.
The surplus power of `H` cancels and the resulting power of `N` is exactly `6+ε`. -/
theorem optimize (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ H X Y N : ℝ,
      0 < H → 0 ≤ X → 0 ≤ Y → 0 < N → X ^ (3 : ℕ) ≤ H → Y ^ (2 : ℕ) ≤ H →
      H ≤ K * (X * Y * N) ^ (1 + δ) → H ≤ C * N ^ (6 + ε) := by
  let δ := ε / (36 + 5 * ε)
  let T := 1 + (5 / 6) * (6 + ε)
  have hd : 0 < δ := by
    unfold δ
    positivity
  have ht : 0 < T := by
    unfold T
    positivity
  have hdt : (1 + δ) * T = 6 + ε := by
    unfold δ T
    field_simp
    ring
  refine ⟨δ, hd, fun K hK => ⟨K ^ T, Real.rpow_pos_of_pos hK _, ?_⟩⟩
  intro H X Y N hH hX hY hN hx hy h
  have hx' : X ≤ H ^ (3 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos hX hH.le (by norm_num), Real.rpow_ofNat]
    exact hx
  have hy' : Y ≤ H ^ (2 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos hY hH.le (by norm_num), Real.rpow_ofNat]
    exact hy
  have hxy : X * Y ≤ H ^ (5 / 6 : ℝ) := by
    rw [show (5 / 6 : ℝ) = 3⁻¹ + 2⁻¹ by norm_num, Real.rpow_add hH]
    exact mul_le_mul hx' hy' hY (Real.rpow_nonneg hH.le _)
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hH ((5 / 6) * (6 + ε)))).mp
  calc
    H ^ ((5 / 6) * (6 + ε)) * H = H ^ T := by
      unfold T
      rw [mul_comm, Real.rpow_add hH, Real.rpow_one]
    _ ≤ (K * (X * Y * N) ^ (1 + δ)) ^ T := Real.rpow_le_rpow hH.le h ht.le
    _ = K ^ T * (X * Y * N) ^ (6 + ε) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul (by positivity), hdt]
    _ ≤ K ^ T * (H ^ (5 / 6 : ℝ) * N) ^ (6 + ε) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hxy hN.le)
          (by positivity)) (Real.rpow_nonneg hK.le _)
    _ = H ^ ((5 / 6) * (6 + ε)) * (K ^ T * N ^ (6 + ε)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hH.le _) hN.le, ← Real.rpow_mul hH.le, mul_left_comm]

end Szpiro
