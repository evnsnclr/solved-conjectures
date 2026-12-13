import GapCorrespondence
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The split cubic and its primes of order exactly one

The reduction and the exponent loss 7J are due to @0thomas,
Left to Solve public problem notes, 2026-12-12 19:38 UTC.
The public note's variables (x,y,z) here become (n,n+a,n+b).
This is a fresh Lean proof of the reduction, independent of the
source author's reported Lean check and of any height theorem.
-/

namespace Gap364

/-- Product of primes occurring to exponent exactly one in m. -/
def simplePart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬p^2 ∣ m), p

/-- The simple-prime product of the three entries taken together. -/
def simpleR (n a b : ℕ) : ℕ := simplePart (n * (n+a) * (n+b))

/-- A bound on all positive ordered triples, without a powerfulness assumption. -/
def SimpleBound : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → ∀ a b : ℕ, 0 < a → a < b →
    n < (b * simpleR n a b)^K

/-- The common square multiplier from the public reduction. -/
def simpleScale (n a b : ℕ) : ℕ := (simpleR n a b * (a * b * (b-a)))^2

theorem simpleR_pos (n a b : ℕ) : 0 < simpleR n a b := by
  unfold simpleR simplePart
  exact Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem simpleScale_pos (n : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    0 < simpleScale n a b := by
  unfold simpleScale
  have hr := simpleR_pos n a b
  have hb := ha.trans hab
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  positivity

theorem simpleScale_le (n : ℕ) {a b : ℕ} (hab : a < b) :
    simpleScale n a b ≤ (b * simpleR n a b)^6 := by
  let S := b * simpleR n a b
  have hb : b ≤ S := Nat.le_mul_of_pos_right _ (simpleR_pos n a b)
  have h1 : a * simpleR n a b ≤ S := Nat.mul_le_mul_right _ hab.le
  have h2 : b - a ≤ S := (Nat.sub_le _ _).trans hb
  calc
    simpleScale n a b = (a * simpleR n a b * b * (b-a))^2 := by
      unfold simpleScale
      ring
    _ ≤ (S * S * S)^2 := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.mul_le_mul h1 hb) h2) 2
    _ = (b * simpleR n a b)^6 := by unfold S; ring

/-- For a simple prime in one entry, either it is simple in the product,
    or it already divides a second entry and is covered by d. -/
private theorem scale_entry {x y z r d : ℕ}
    (hr : r = simplePart (x * y * z)) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : ∀ p : ℕ, p ∣ x → p ∣ y → p ∣ d)
    (hxz : ∀ p : ℕ, p ∣ x → p ∣ z → p ∣ d) :
    ((r * d)^2 * x).Powerful := by
  intro p hp
  obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases hx2 : p^2 ∣ x
  · exact dvd_mul_of_dvd_right hx2 _
  have hrd : p ∣ r * d := by
    rcases hpr.dvd_mul.mp hdvd with hp2 | hpx
    · exact hpr.dvd_of_dvd_pow hp2
    by_cases hpyz : p ∣ y * z
    · apply dvd_mul_of_dvd_right
      rcases hpr.dvd_mul.mp hpyz with hpy | hpz
      · exact hxy p hpx hpy
      · exact hxz p hpx hpz
    apply dvd_mul_of_dvd_left
    rw [hr, simplePart]
    apply Finset.dvd_prod_of_mem (fun q : ℕ => q)
    refine Finset.mem_filter.mpr ⟨hpr.mem_primeFactors
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpx _) _) (by positivity), ?_⟩
    rw [mul_assoc]
    have hcop := (hpr.coprime_iff_not_dvd.mpr hpyz).pow_left 2
    exact fun h => hx2 (hcop.dvd_of_dvd_mul_right h)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hrd 2) _

/-- A common multiplier at most the sixth power of bR makes each entry powerful. -/
theorem simpleScale_powerful {n a b : ℕ} (hn : 0 < n) :
    (simpleScale n a b * n).Powerful ∧
    (simpleScale n a b * (n+a)).Powerful ∧
    (simpleScale n a b * (n+b)).Powerful := by
  let d := a * b * (b-a)
  have h1 : 0 < n+a := by omega
  have h2 : 0 < n+b := by omega
  have h01 : ∀ p : ℕ, p ∣ n → p ∣ n+a → p ∣ d := by
    intro p hp hq
    have hpa : p ∣ a := by simpa using Nat.dvd_sub hq hp
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa _) _
  have h02 : ∀ p : ℕ, p ∣ n → p ∣ n+b → p ∣ d := by
    intro p hp hq
    have hpb : p ∣ b := by simpa using Nat.dvd_sub hq hp
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb _) _
  have h12 : ∀ p : ℕ, p ∣ n+a → p ∣ n+b → p ∣ d := by
    intro p hp hq
    have hpba : p ∣ b-a := by
      rw [show b - a = n+b - (n+a) by omega]
      exact Nat.dvd_sub hq hp
    exact dvd_mul_of_dvd_right hpba _
  have hr1 : simpleR n a b = simplePart ((n+a) * n * (n+b)) := by
    rw [simpleR, mul_comm n (n+a)]
  have hr2 : simpleR n a b = simplePart ((n+b) * n * (n+a)) := by
    rw [simpleR, mul_comm (n * (n+a)), ← mul_assoc]
  exact ⟨scale_entry (r := simpleR n a b) rfl hn h1 h2 h01 h02,
    scale_entry hr1 h1 hn h2 (fun p u v => h01 p v u) h12,
    scale_entry hr2 h2 hn h1 (fun p u v => h02 p v u) (fun p u v => h12 p v u)⟩

theorem simpleR_eq_one {n a b : ℕ} (hn : 0 < n) (h0 : n.Powerful)
    (h1 : (n+a).Powerful) (h2 : (n+b).Powerful) : simpleR n a b = 1 := by
  unfold simpleR simplePart
  apply Finset.prod_eq_one
  intro p hp
  obtain ⟨hp', hsq⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp'
  exfalso
  apply hsq
  rcases hpr.dvd_mul.mp hdvd with h01 | hp2
  · apply dvd_mul_of_dvd_left
    rcases hpr.dvd_mul.mp h01 with hp0 | hp1
    · exact dvd_mul_of_dvd_left (h0 p (hpr.mem_primeFactors hp0 hn.ne')) _
    · exact dvd_mul_of_dvd_right (h1 p (hpr.mem_primeFactors hp1 (by omega))) _
  · exact dvd_mul_of_dvd_right (h2 p (hpr.mem_primeFactors hp2 (by omega))) _

private theorem integer_gap (h : LogBound) :
    ∃ J : ℕ, 0 < J ∧ ∀ n a b : ℕ, 0 < a → a < b →
      n.Powerful → (n+a).Powerful → (n+b).Powerful → n < b^J := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨J, hJ⟩ := exists_nat_gt (max K 0)
  have hj : (0 : ℝ) < J := (le_max_right _ _).trans_lt hJ
  have hj' : 0 < J := by exact_mod_cast hj
  refine ⟨J, hj', ?_⟩
  intro n a b ha hab p0 p1 p2
  by_cases hbn : b ≤ n
  · have hnear : Near n a b := ⟨ha, hab, hbn, p0, p1, p2⟩
    have hb : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hlog : Real.log n < Real.log ((b : ℝ)^J) := by
      rw [Real.log_pow]
      exact (hK n a b hnear).trans_lt
        (mul_lt_mul_of_pos_right ((le_max_left K 0).trans_lt hJ) (Real.log_pos hb))
    have hlt := (Real.log_lt_log_iff (Nat.cast_pos.mpr hnear.hn)
      (pow_pos (zero_lt_one.trans hb) J)).mp hlog
    exact_mod_cast hlt
  · exact (lt_of_not_ge hbn).trans_le (Nat.le_self_pow hj'.ne' b)

theorem simpleBound_of_logBound (h : LogBound) : SimpleBound := by
  obtain ⟨J, hJ, gap⟩ := integer_gap h
  refine ⟨7 * J, by positivity, ?_⟩
  intro n hn a b ha hab
  let T := simpleScale n a b
  let S := b * simpleR n a b
  have hT : 0 < T := simpleScale_pos n ha hab
  have hS : b ≤ S := Nat.le_mul_of_pos_right _ (simpleR_pos n a b)
  obtain ⟨p0, p1, p2⟩ := simpleScale_powerful (a := a) (b := b) hn
  have hnear : T * n < (T * b)^J :=
    gap (T * n) (T * a) (T * b) (Nat.mul_pos hT ha) (Nat.mul_lt_mul_of_pos_left hab hT)
      p0 (by rw [← mul_add]; exact p1) (by rw [← mul_add]; exact p2)
  have hwidth : T * b ≤ S^7 := by
    rw [show 7 = 6 + 1 by decide, pow_succ]
    exact Nat.mul_le_mul (simpleScale_le n hab) hS
  calc
    n ≤ T * n := Nat.le_mul_of_pos_left _ hT
    _ < (T * b)^J := hnear
    _ ≤ (S^7)^J := Nat.pow_le_pow_left hwidth _
    _ = S^(7 * J) := (pow_mul _ _ _).symm

theorem logBound_of_simpleBound (h : SimpleBound) : LogBound := by
  obtain ⟨K, _, hK⟩ := h
  refine ⟨K, ?_⟩
  intro n a b hnear
  have hx := hK n hnear.hn a b hnear.ha hnear.hab
  rw [simpleR_eq_one hnear.hn hnear.p0 hnear.p1 hnear.p2, mul_one] at hx
  have hreal : (n : ℝ) ≤ (b : ℝ)^K := by exact_mod_cast hx.le
  have hl := Real.log_le_log (Nat.cast_pos.mpr hnear.hn) hreal
  rwa [Real.log_pow] at hl

theorem logBound_iff_simpleBound : LogBound ↔ SimpleBound :=
  ⟨simpleBound_of_logBound, logBound_of_simpleBound⟩

theorem strong_iff_simpleBound : Strong ↔ SimpleBound :=
  logBound_iff_strong.symm.trans logBound_iff_simpleBound

end Gap364

#print axioms Gap364.simpleScale_le
#print axioms Gap364.simpleScale_powerful
#print axioms Gap364.logBound_iff_simpleBound
#print axioms Gap364.strong_iff_simpleBound
