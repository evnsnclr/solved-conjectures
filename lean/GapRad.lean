import GapBase
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-!
For a tuple supported on n (n+a) (n+b) a b the projective radical
is at most half the logarithm of n (n+a) (n+b) a² b².
We compare at every place, including infinity, then take the mean.
-/

namespace Gap364

open NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

private lemma square_dvd_support {n a b p : ℕ} (h : Near n a b) (hp : p.Prime)
    (hd : p ∣ n * (n+a) * (n+b) * a * b) :
    p^2 ∣ n * (n+a) * (n+b) * a^2 * b^2 := by
  have hn := h.hn
  rcases hp.dvd_mul.mp hd with hd | hd
  · apply dvd_mul_of_dvd_left
    rcases hp.dvd_mul.mp hd with hd | hd
    · apply dvd_mul_of_dvd_left
      rcases hp.dvd_mul.mp hd with hd | hd
      · apply dvd_mul_of_dvd_left
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact dvd_mul_of_dvd_left (h.p0 p (hp.mem_primeFactors hd hn.ne')) _
        · exact dvd_mul_of_dvd_right (h.p1 p (hp.mem_primeFactors hd (by omega))) _
      · exact dvd_mul_of_dvd_right (h.p2 p (hp.mem_primeFactors hd (by omega))) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _

private lemma abv_nat_le (v : FinPlace ℚ) (k : ℕ) : v.abv (k : ℚ) ≤ 1 :=
  v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv)

private lemma abv_nat_eq (v : FinPlace ℚ) {k : ℕ} (hd : ¬ v.resPrime.val ∣ k) :
    v.abv (k : ℚ) = 1 := by
  have ht := (v.abv_eq_one_iff (k : 𝓞 ℚ)).mpr (mt (v.natCast_mem k).mp hd)
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using ht

private lemma twice_step_le (v : FinPlace ℚ) {U : ℕ} (hu : 0 < U)
    (hd : v.resPrime.val ^ 2 ∣ U) :
    2 * step v.place ≤ -Real.log (v.abv (U : ℚ)) := by
  have hm : v.abv (U : ℚ) ≤ v.abv ((v.resPrime.val ^ 2 : ℕ) : ℚ) := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (abv_nat_le v k)
  have hl := Real.log_le_log (v.abv.pos (by exact_mod_cast hu.ne')) hm
  rw [Nat.cast_pow, map_pow, v.abv_resPrime, Real.log_pow, Real.log_inv] at hl
  have hstep : step v.place ≤ Real.log (v.resPrime.val : ℝ) := by
    rw [← ram_add_step]
    exact le_add_of_nonneg_left (ram_nonneg _)
  norm_num at hl
  linarith only [hl, hstep]

private lemma local_rad_bound {ι : Type} {n a b : ℕ} (h : Near n a b)
    {A : ι → ℚ}
    (hs : ∀ i, ∃ k : ℕ, A i = (k : ℚ) ∧ k ∣ n*(n+a)*(n+b)*a*b)
    (v : Place ℚ) :
    2 * localRad A v ≤
      Gauge.arch v (Real.log ((n*(n+a)*(n+b)*a^2*b^2 : ℕ) : ℝ)) -
        Real.log (v.abv ((n*(n+a)*(n+b)*a^2*b^2 : ℕ) : ℚ)) := by
  let U := n*(n+a)*(n+b)*a^2*b^2
  have hn := h.hn
  have ha := h.ha
  have hb : 0 < b := ha.trans h.hab
  have hu : 0 < U := by unfold U; positivity
  cases v with
  | inf w =>
    rw [localRad_inf, Gauge.arch_eq (by simp : Gauge.IsArch (Place.inf w))]
    change 2 * (0 : ℝ) ≤ Real.log (U : ℝ) - Real.log (w (U : ℚ))
    rw [NumberField.InfinitePlace.map_natCast]
    simp
  | fin w =>
    rw [Gauge.arch_eq_zero (by simp : ¬ Gauge.IsArch (Place.fin w)), zero_sub]
    change 2 * localRad A w.place ≤ -Real.log (w.abv (U : ℚ))
    by_cases hd : w.resPrime.val ∣ n*(n+a)*(n+b)*a*b
    · exact (mul_le_mul_of_nonneg_left (localRad_le A w.place) (by norm_num : (0:ℝ) ≤ 2)).trans
        (twice_step_le w hu (square_dvd_support h w.resPrime.property hd))
    · have he : ∀ i, w.place.abv (A i) = 1 := by
        intro i
        obtain ⟨k, hk, hk'⟩ := hs i
        rw [hk]
        exact abv_nat_eq w (fun hp => hd (hp.trans hk'))
      rw [localRad_eq_zero (fun i j => (he i).trans (he j).symm), mul_zero]
      exact neg_nonneg.mpr (Real.log_nonpos (w.abv.nonneg _) (abv_nat_le w U))

theorem rad_upper {ι : Type} [Fintype ι] {n a b : ℕ} (h : Near n a b)
    {A : ι → ℚ} (ha : ∀ i, A i ≠ 0)
    (hs : ∀ i, ∃ k : ℕ, A i = (k : ℚ) ∧ k ∣ n*(n+a)*(n+b)*a*b) :
    radical A ≤ (3/2 : ℝ) * Real.log ((n+b : ℕ) : ℝ) + 2 * Real.log b := by
  let U := n*(n+a)*(n+b)*a^2*b^2
  have hn := h.hn
  have hap := h.ha
  have hab := h.hab
  have hb : 0 < b := hap.trans hab
  have hu : 0 < U := by unfold U; positivity
  have hr : Gauge.HasMean (localRad A) (radical A) :=
    ⟨localRad_fin ha, (radical_eq_mean A).symm⟩
  have hm := (Gauge.hasMean_arch (P := Place ℚ) (Real.log (U : ℝ))).sub
    (Gauge.hasMean_log (P := Place ℚ) (U : ℚ))
  have hrad := (hr.const_mul 2).le hm (local_rad_bound h hs)
  have hbound : U ≤ (n+b)^3 * b^4 := by
    calc
      U ≤ (n+b)*(n+b)*(n+b)*b^2*b^2 := by
        unfold U
        gcongr <;> omega
      _ = _ := by ring
  have hl := Real.log_le_log (show 0 < (U : ℝ) by exact_mod_cast hu)
    (show (U : ℝ) ≤ ((n+b : ℕ) : ℝ)^3 * (b : ℝ)^4 by exact_mod_cast hbound)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hrad, hl]

end Gap364
