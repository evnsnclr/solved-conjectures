import MovingBase
import GapGenericData
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound

/-!
A frame with no powerfulness hypothesis. This output measures the excess
over the full logarithmic radical, with an arbitrarily small height loss.
-/
namespace Gap364.Moving
open Gap364.Generic (vals)
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem entries {n a b : ℕ} (h : SmallGap n a b) (i : Fin 5) :
    ∃ k : ℕ, vals n a b i = (k : ℚ) ∧ 0 < k ∧ k ≤ n+b ∧
      k ∣ n*(n+a)*(n+b)*a*b := by
  have hn := h.hn
  have ha := h.ha
  have hab := h.hab
  fin_cases i
  · refine ⟨n,rfl,hn,by omega,(n+a)*(n+b)*a*b,?_⟩
    ring
  · refine ⟨a,rfl,ha,by omega,n*(n+a)*(n+b)*b,?_⟩
    ring
  · refine ⟨b,rfl,by omega,by omega,n*(n+a)*(n+b)*a,?_⟩
    ring
  · refine ⟨n+a,rfl,by omega,by omega,n*(n+b)*a*b,?_⟩
    ring
  · refine ⟨n+b,rfl,by omega,le_rfl,n*(n+a)*a*b,?_⟩
    ring

theorem factor_eq (m : ℕ) (hm : 0 < m) :
    factor (Fin 3) (Fin 5) (4500*m) = (3+1/(m:ℝ) : ℝ) := by
  norm_num [factor]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem numeric {m n a b : ℕ} (hm : 0 < m) (h : SmallGap n a b)
    {X Y R C : ℝ}
    (lower : 3*X + Real.log ((n*(n+a)*(n+b) : ℕ) : ℝ)
      - Real.log ((1 : ℕ) : ℝ) - Real.log ((n*a*b : ℕ) : ℝ) ≤ Y)
    (upper : Y ≤ (3+1/(m:ℝ)) * X + R + C)
    (height : X ≤ Real.log ((n+b : ℕ) : ℝ))
    (radical : R ≤ Quartic.count (n*(n+a)*(n+b)) + 2 * Real.log b) :
    excess m n a b ≤ 5 * Real.log b + C := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hab := h.hab
  have hbn := h.hbn
  have mono (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
      Real.log x ≤ Real.log y :=
    Real.log_le_log (by positivity) (by exact_mod_cast hxy)
  have log_upper : Real.log ((n+b : ℕ) : ℝ) ≤ Real.log n + Real.log b := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show n+b ≤ n*b by nlinarith [Nat.mul_le_mul_left n hb])
  have he : (1/(m:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m), one_mul]
    exact_mod_cast (show 1 ≤ m from hm)
  have hcost : 1/(m:ℝ)*X ≤ 1/(m:ℝ)*Real.log n + Real.log b := by
    calc
      _ ≤ 1/(m:ℝ) * (Real.log n + Real.log b) :=
        mul_le_mul_of_nonneg_left (height.trans log_upper) (by positivity)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left (Real.log_natCast_nonneg b) he)
  have hb' : 0 < b := by omega
  simp only [Nat.cast_mul, Nat.cast_one, Real.log_one] at lower
  repeat rw [Real.log_mul (by positivity) (by positivity)] at lower
  unfold excess
  linarith only [lower, upper, hcost, radical,
    mono n (n+a) hn (by omega), mono n (n+b) hn (by omega), mono a b ha hab.le]

end Gap364.Moving
#print axioms Gap364.Moving.numeric
