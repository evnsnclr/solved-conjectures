import MovingBase
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-!
# A projective radical bound for arbitrary positive shifted arguments

Replace W = n(n+a)(n+b) by its distinct-prime product when comparing
the local radical to finite logarithms. No powerfulness assumption is used.
-/

namespace Gap364.Moving

open Quartic NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

private def distinctPart (W : ℕ) : ℕ := ∏ p ∈ W.primeFactors, p

private lemma distinct_pos (W : ℕ) : 0 < distinctPart W :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_distinct (W : ℕ) :
    Real.log (distinctPart W : ℝ) = count W := by
  rw [distinctPart, Nat.cast_prod, count]
  exact Real.log_prod fun _ hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma support_dvd {W a b p : ℕ} (hw : 0 < W) (hp : p.Prime)
    (hd : p ∣ W*a*b) : p ∣ distinctPart W*a*b := by
  rcases hp.dvd_mul.mp hd with hd | hd
  · apply dvd_mul_of_dvd_left
    rcases hp.dvd_mul.mp hd with hd | hd
    · apply dvd_mul_of_dvd_left
      exact Finset.dvd_prod_of_mem (fun t : ℕ => t) (hp.mem_primeFactors hd hw.ne')
    · exact dvd_mul_of_dvd_right hd _
  · exact dvd_mul_of_dvd_right hd _

private lemma abv_nat_le (v : FinPlace ℚ) (k : ℕ) : v.abv (k : ℚ) ≤ 1 :=
  v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv)

private lemma abv_nat_eq (v : FinPlace ℚ) {k : ℕ} (hd : ¬ v.resPrime.val ∣ k) :
    v.abv (k : ℚ) = 1 := by
  have ht := (v.abv_eq_one_iff (k : 𝓞 ℚ)).mpr (mt (v.natCast_mem k).mp hd)
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using ht

private lemma step_le_of_dvd (v : FinPlace ℚ) {U : ℕ} (hu : 0 < U)
    (hd : v.resPrime.val ∣ U) : step v.place ≤ -Real.log (v.abv (U : ℚ)) := by
  have hm : v.abv (U : ℚ) ≤ v.abv (v.resPrime.val : ℚ) := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (abv_nat_le v k)
  have hl := Real.log_le_log (v.abv.pos (by exact_mod_cast hu.ne')) hm
  rw [v.abv_resPrime, Real.log_inv] at hl
  have hstep : step v.place ≤ Real.log (v.resPrime.val : ℝ) := by
    rw [← ram_add_step]
    exact le_add_of_nonneg_left (ram_nonneg _)
  linarith only [hl, hstep]

private lemma local_rad_bound {ι : Type} {W a b : ℕ}
    (hw : 0 < W) (hu : 0 < distinctPart W*a*b) {A : ι → ℚ}
    (hs : ∀ i, ∃ k : ℕ, A i = (k : ℚ) ∧ k ∣ W*a*b)
    (v : Place ℚ) :
    localRad A v ≤
      Gauge.arch v (Real.log ((distinctPart W*a*b : ℕ) : ℝ)) -
        Real.log (v.abv ((distinctPart W*a*b : ℕ) : ℚ)) := by
  let U := distinctPart W*a*b
  cases v with
  | inf w =>
    rw [localRad_inf, Gauge.arch_eq (by simp : Gauge.IsArch (Place.inf w))]
    change (0 : ℝ) ≤ Real.log (U : ℝ) - Real.log (w (U : ℚ))
    rw [NumberField.InfinitePlace.map_natCast]
    simp
  | fin w =>
    rw [Gauge.arch_eq_zero (by simp : ¬ Gauge.IsArch (Place.fin w)), zero_sub]
    change localRad A w.place ≤ -Real.log (w.abv (U : ℚ))
    by_cases hd : w.resPrime.val ∣ W*a*b
    · exact (localRad_le A w.place).trans
        (step_le_of_dvd w hu (support_dvd hw w.resPrime.property hd))
    · have he : ∀ i, w.place.abv (A i) = 1 := by
        intro i
        obtain ⟨k, hk, hk'⟩ := hs i
        rw [hk]
        exact abv_nat_eq w (fun hp => hd (hp.trans hk'))
      rw [localRad_eq_zero (fun i j => (he i).trans (he j).symm)]
      exact neg_nonneg.mpr (Real.log_nonpos (w.abv.nonneg _) (abv_nat_le w U))

theorem rad_upper {ι : Type} [Fintype ι] {n a b : ℕ} (h : SmallGap n a b)
    {A : ι → ℚ} (ha : ∀ i, A i ≠ 0)
    (hs : ∀ i, ∃ k : ℕ, A i = (k : ℚ) ∧ k ∣ n*(n+a)*(n+b)*a*b) :
    radical A ≤ count (n*(n+a)*(n+b)) + 2 * Real.log b := by
  let W := n*(n+a)*(n+b)
  let U := distinctPart W*a*b
  have hn := h.hn
  have hap := h.ha
  have hb : 0 < b := hap.trans h.hab
  have hw : 0 < W := by unfold W; positivity
  have hd := distinct_pos W
  have hu : 0 < U := Nat.mul_pos (Nat.mul_pos hd hap) hb
  have hr : Gauge.HasMean (localRad A) (radical A) :=
    ⟨localRad_fin ha, (radical_eq_mean A).symm⟩
  have hm := (Gauge.hasMean_arch (P := Place ℚ) (Real.log (U : ℝ))).sub
    (Gauge.hasMean_log (P := Place ℚ) (U : ℚ))
  have hrad := hr.le hm (local_rad_bound (a := a) (b := b) hw hu hs)
  have hlog : Real.log (U : ℝ) = count W + Real.log a + Real.log b := by
    unfold U
    simp only [Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), log_distinct]
  have hab := Real.log_le_log (show 0 < (a : ℝ) by exact_mod_cast hap)
    (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast h.hab.le)
  change radical A ≤ count W + 2 * Real.log b
  linarith only [hrad, hlog, hab]

end Gap364.Moving

#print axioms Gap364.Moving.rad_upper
