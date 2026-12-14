import ShearEval
import PencilTransfer

/-!
# A monic denominator at an integral sheared coordinate

When |x| ≤ 1 and |y| > 1, the monic leading term in y dominates.
The total degree estimate is required only on the numerator.
-/

open Polynomial
namespace MO21003
noncomputable section

theorem natDegree_shear_le (c : ℚ) (P : Binary) : (shear c P).natDegree ≤ P.totalDegree := by
  by_cases hz : shear c P = 0
  · simp [hz]
  exact (Nat.le_add_right _ _).trans
    ((shear_degree c P).natDegree_le _ (leadingCoeff_ne_zero.mpr hz))

theorem monic_sub_constant {p : ℚ[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0) (b : ℚ) :
    (p - C (C b)).Monic := by
  rw [Monic.def, leadingCoeff, natDegree_sub_C, coeff_sub, coeff_C, ite_eq_right hd, sub_zero]
  exact hm.coeff_natDegree

variable {K Γ : Type*} [Field K] [Algebra ℚ K] [LinearOrderedCommGroupWithZero Γ]

theorem member_sub_constant (p : ℚ[X][X]) (x : K) (b : ℚ) :
    member (p - C (C b)) x = member p x - C (algebraMap ℚ K b) := by
  rw [member, member, Polynomial.map_sub, Polynomial.map_C]
  simp

theorem member_constant_mul (p : ℚ[X][X]) (x : K) (b : ℚ) :
    member (C (C b) * p) x = C (algebraMap ℚ K b) * member p x := by
  rw [member, member, Polynomial.map_mul, Polynomial.map_C]
  simp

variable (V : Valuation K Γ)

/-- Any valuation trivial on positive integers takes rational constants into
the valuation ring. -/
theorem rational_le_one (hnat : ∀ n : ℕ, n ≠ 0 → V (n : K) = 1)
    (a : ℚ) : V (algebraMap ℚ K a) ≤ 1 := by
  have ha : algebraMap ℚ K a = (a : K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) a
  rw [ha, Rat.cast_def, map_div₀, hnat _ a.den_ne_zero, div_one]
  have hb (n : ℕ) : V (n : K) ≤ 1 := by
    by_cases h : n = 0
    · simp [h]
    exact (hnat n h).le
  rcases Int.natAbs_eq a.num with h | h
  · rw [h, Int.cast_natCast]
    exact hb _
  rw [h, Int.cast_neg, V.map_neg, Int.cast_natCast]
  exact hb _

private theorem member_coeff_le_one (hQ : ∀ a : ℚ, V (algebraMap ℚ K a) ≤ 1)
    {x : K} (hx : V x ≤ 1) (p : ℚ[X][X]) (i : ℕ) :
    V ((member p x).coeff i) ≤ 1 := by
  rw [member, coeff_map]
  change V (aeval x (p.coeff i)) ≤ 1
  rw [aeval_eq_sum_range]
  apply V.map_sum_le
  intro j _
  rw [Algebra.smul_def, V.map_mul, V.map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans (hQ _)

private theorem member_eval_le (hQ : ∀ a : ℚ, V (algebraMap ℚ K a) ≤ 1)
    {x y : K} (hx : V x ≤ 1) (hy : 1 < V y) (p : ℚ[X][X]) :
    V ((member p x).eval y) ≤ V y ^ p.natDegree := by
  rw [eval_eq_sum_range]
  apply V.map_sum_le
  intro i hi
  rw [V.map_mul, V.map_pow]
  apply le_trans (mul_le_of_le_one_left zero_le (member_coeff_le_one V hQ hx p i))
  exact pow_le_pow_right₀ hy.le
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans natDegree_map_le)

theorem monic_member_eval (hQ : ∀ a : ℚ, V (algebraMap ℚ K a) ≤ 1)
    {x y : K} (hx : V x ≤ 1) (hy : 1 < V y) {p : ℚ[X][X]} (hm : p.Monic) :
    V ((member p x).eval y) = V y ^ p.natDegree := by
  have hm' : (member p x).Monic := hm.map _
  have hd : (member p x).natDegree = p.natDegree := hm.natDegree_map _
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm'.coeff_natDegree, one_mul]
  rw [V.map_add_eq_of_lt_right, V.map_pow, hd]
  rw [V.map_pow]
  apply V.map_sum_lt' (pow_pos (zero_lt_one.trans hy) _)
  intro i hi
  rw [V.map_mul, V.map_pow]
  exact (mul_le_of_le_one_left zero_le (member_coeff_le_one V hQ hx p i)).trans_lt
    (pow_lt_pow_right₀ hy (Finset.mem_range.mp hi))

/-- The first alternative in the pole test. -/
theorem finite_coordinate_pole (hQ : ∀ a : ℚ, V (algebraMap ℚ K a) ≤ 1)
    {x y : K} (hx : V x ≤ 1) (hy : 1 < V y) {p q : ℚ[X][X]}
    (hm : p.Monic) (hd : q.natDegree + 1 < p.natDegree) :
    V (x * y * ((member q x).eval y / (member p x).eval y)) < 1 := by
  rw [← mul_div_assoc, map_div₀, monic_member_eval V hQ hx hy hm,
    div_lt_one₀ (pow_pos (zero_lt_one.trans hy) _), V.map_mul, V.map_mul]
  calc
    _ ≤ V y * V ((member q x).eval y) := mul_le_mul_left (mul_le_of_le_one_left zero_le hx) _
    _ ≤ V y * V y ^ q.natDegree := mul_le_mul_right (member_eval_le V hQ hx hy q) _
    _ < _ := by rw [← pow_succ']; exact pow_lt_pow_right₀ hy hd

end
end MO21003
#print axioms MO21003.finite_coordinate_pole
