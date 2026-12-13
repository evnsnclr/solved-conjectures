import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import Mathlib.Algebra.BigOperators.Fin
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

-- Source unit GapBase.lean
/-!
A minimal statement environment for the present Erdős 364 strong project.
Nat.Full and Nat.Powerful below have the definitions from Formal Conjectures,
FormalConjecturesForMathlib/Data/Nat/Full.lean (2025 The Formal Conjectures Authors,
Apache-2.0). No open problem, conjectural axiom or other theorem is imported
from Formal Conjectures. This file needs only Mathlib.
-/
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

namespace Gap364

structure Near (n a b : ℕ) : Prop where
  ha : 0 < a
  hab : a < b
  hbn : b ≤ n
  p0 : n.Powerful
  p1 : (n+a).Powerful
  p2 : (n+b).Powerful

theorem Near.hb {n a b : ℕ} (h : Near n a b) : 2 ≤ b := by
  have := h.ha
  have := h.hab
  omega

theorem Near.hn {n a b : ℕ} (h : Near n a b) : 0 < n := by
  have := h.hb
  have := h.hbn
  omega

def LogBound : Prop :=
  ∃ K : ℝ, ∀ n a b : ℕ, Near n a b → Real.log n ≤ K * Real.log b

end Gap364

-- Source unit GapFinish.lean
/-!
# Erdős #364, conversion of the logarithmic estimate

The estimate is needed only for shifts b ≤ n. This file handles every
other case (including n = 0) and specializes to the exact Nat.nth
enumeration from the Formal Conjectures statement.
-/

namespace Gap364

private theorem squares_powerful (m : ℕ) : Nat.Powerful (m ^ 2) := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdvd) 2

theorem powerful_infinite : (Set.ofPred Nat.Powerful).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  exact ⟨(n + 1) ^ 2, squares_powerful _, by nlinarith⟩

/-- A single real exponent for all triples, including nonconsecutive indices. -/
theorem all_shifts_of_logBound (h : LogBound) :
    ∃ (c : ℝ) (_h : c > 0), ∀ n a b : ℕ, 0 < a → a < b →
      n.Powerful → (n+a).Powerful → (n+b).Powerful →
      (n : ℝ) ^ c < (b : ℝ) := by
  obtain ⟨K, hK⟩ := h
  have hM : 0 < max K 1 + 1 := by linarith [le_max_right K 1]
  have hc : 0 < (max K 1 + 1)⁻¹ := inv_pos.mpr hM
  refine ⟨(max K 1 + 1)⁻¹, hc, ?_⟩
  intro n a b ha hab hn hy hz
  have hb : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · rw [h0, Nat.cast_zero, Real.zero_rpow hc.ne']
    exact hb0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hblog := Real.log_pos hb
  have hlog : Real.log n ≤ max K 1 * Real.log b := by
    by_cases hbn : b ≤ n
    · exact (hK n a b ⟨ha, hab, hbn, hn, hy, hz⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 1) hblog.le)
    · have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (lt_of_not_ge hbn).le
      calc
        Real.log n ≤ Real.log b := Real.log_le_log hn0 hnb
        _ = 1 * Real.log b := (one_mul _).symm
        _ ≤ max K 1 * Real.log b :=
          mul_le_mul_of_nonneg_right (le_max_right K 1) hblog.le
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hn0 _) hb0, Real.log_rpow hn0,
    inv_mul_lt_iff₀ hM, add_mul, one_mul]
  exact hlog.trans_lt (lt_add_of_pos_right _ hblog)

/-- Exact shape of Erdős #364, strong variant, including index zero. -/
theorem finish (h : LogBound) :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c := by
  obtain ⟨c, hc, hgap⟩ := all_shifts_of_logBound h
  refine ⟨c, hc, ?_⟩
  intro k
  let n := Nat.nth Nat.Powerful k
  let y := Nat.nth Nat.Powerful (k + 1)
  let z := Nat.nth Nat.Powerful (k + 2)
  have hny : n < y := Nat.nth_strictMono powerful_infinite (Nat.lt_succ_self k)
  have hyz : y < z := Nat.nth_strictMono powerful_infinite (Nat.lt_succ_self (k+1))
  have hnz : n ≤ z := (hny.trans hyz).le
  have hy : (n + (y - n)).Powerful := by
    rw [Nat.add_sub_of_le hny.le]
    exact Nat.nth_mem_of_infinite powerful_infinite (k+1)
  have hz : (n + (z - n)).Powerful := by
    rw [Nat.add_sub_of_le hnz]
    exact Nat.nth_mem_of_infinite powerful_infinite (k+2)
  have span := hgap n (y-n) (z-n) (by omega) (by omega)
    (Nat.nth_mem_of_infinite powerful_infinite k) hy hz
  simpa only [Nat.cast_sub hnz] using span

end Gap364

-- Source unit GapSlope.lean
/-!
Binary exceptional loci and the integral parameter of a fixed rational direction.
Only elementary polynomial and rational arithmetic enter these two reductions.
-/

namespace Gap364

open MvPolynomial

private theorem slope_scale {d : ℕ} {P : MvPolynomial (Fin 2) ℚ}
    (hd : P.IsHomogeneous d) (x y : ℚ) (hy : y ≠ 0) :
    eval ![x, y] P = y ^ d * eval ![x / y, 1] P := by
  have hxy : (![x, y] : Fin 2 → ℚ) = fun i => y * (![x / y, 1] : Fin 2 → ℚ) i := by
    funext i
    fin_cases i
    · change x = y * (x / y)
      field_simp
    · change y = y * 1
      rw [mul_one]
  rw [hxy, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hd.degree_eq_sum_deg_support hm]
  ring

/-- On a homogeneous binary zero locus with t nonzero, n/t is a root of a fixed
nonzero univariate polynomial. Its finitely many rational roots are bounded above. -/
theorem exceptional_two {d : ℕ} (P : MvPolynomial (Fin 2) ℚ) (hp : P ≠ 0)
    (hd : P.IsHomogeneous d) :
    ∃ K : ℝ, ∀ n t b : ℕ, 0 < n → 0 < t → t ≤ b → 2 ≤ b →
      MvPolynomial.eval ![(n : ℚ), (t : ℚ)] P = 0 →
      Real.log n ≤ K * Real.log b := by
  let F := (MvPolynomial.finSuccEquiv ℚ 1 P).map (eval ![(1 : ℚ)])
  have heval (x : ℚ) : F.eval x = eval ![x, (1 : ℚ)] P :=
    (MvPolynomial.eval_eq_eval_mv_eval' ![(1 : ℚ)] x P).symm
  have hf : F ≠ 0 := by
    intro hz
    apply hp
    refine MvPolynomial.funext_set (fun _ : Fin 2 => ({0} : Set ℚ)ᶜ)
      (fun _ => (Set.finite_singleton (0 : ℚ)).infinite_compl) ?_
    intro x hx
    have hx1 : x 1 ≠ 0 := hx 1 (Set.mem_univ _)
    have hvec : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [map_zero, hvec, slope_scale hd _ _ hx1, ← heval, hz, Polynomial.eval_zero, mul_zero]
  obtain ⟨A, hA⟩ := F.exists_max_root hf
  let M : ℝ := max 1 (A : ℝ)
  have hm : 1 ≤ M := le_max_left _ _
  have hmpos : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log M / Real.log 2 + 1, ?_⟩
  intro n t b hn ht htb hb he
  have htq : (t : ℚ) ≠ 0 := by positivity
  have hr : F.IsRoot ((n : ℚ) / t) := by
    rw [Polynomial.IsRoot.def, heval]
    rw [slope_scale hd _ _ htq] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ htq)
  have hnr : (n : ℝ) / t ≤ (A : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr (hA _ hr)
  have hnM : (n : ℝ) ≤ M * b := by
    have hnt : (n : ℝ) ≤ M * t :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mp (hnr.trans (le_max_right _ _))
    exact hnt.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast htb) hmpos.le)
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  calc
    Real.log n ≤ Real.log (M * b) := Real.log_le_log (by positivity) hnM
    _ = Real.log M + Real.log b := Real.log_mul hmpos.ne' hbpos.ne'
    _ ≤ (Real.log M / Real.log 2 + 1) * Real.log b := by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hbR)
        (div_nonneg (Real.log_nonneg hm) hlog.le)
      rw [div_mul_cancel₀ _ hlog.ne'] at hmul
      rw [add_mul, one_mul]
      exact add_le_add_left hmul _

/-- A fixed slope in (0,1) has one primitive positive integral direction. -/
theorem ratio_param (q : ℚ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ r m : ℕ, 0 < r ∧ r < m ∧
      ∀ a b : ℕ, 0 < a → a < b → (a : ℚ) / b = q →
      ∃ t : ℕ, 0 < t ∧ a = r*t ∧ b = m*t := by
  have hn : 0 < q.num := Rat.num_pos.mpr h0
  have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hn.le
  have hq : (q.num.natAbs : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, hnat, q.num_div_den]
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hlt : (q.num.natAbs : ℚ) < q.den :=
    (div_lt_one hden).mp (hq.trans_lt h1)
  refine ⟨q.num.natAbs, q.den, by omega, by exact_mod_cast hlt, ?_⟩
  intro a b ha hab he
  have hb : 0 < b := lt_trans ha hab
  have hmul : a * q.den = q.num.natAbs * b := by
    have h := (div_eq_div_iff (by positivity : (b : ℚ) ≠ 0) hden.ne').mp
      (he.trans hq.symm)
    exact_mod_cast h
  have hd : q.den ∣ b := by
    apply q.reduced.symm.dvd_of_dvd_mul_left
    rw [← hmul]
    exact dvd_mul_left q.den a
  obtain ⟨t, hbt⟩ := hd
  refine ⟨t, Nat.pos_of_ne_zero ?_, ?_, hbt⟩
  · intro ht
    simp [ht] at hbt
    omega
  · apply Nat.eq_of_mul_eq_mul_right q.den_pos
    rw [hmul, hbt]
    ring

end Gap364

-- Source unit GapPolynomial.lean
/-!
A homogeneous ternary exceptional polynomial controls the size of the first
coordinate away from finitely many rational slopes. The argument strips off
the lowest first-variable power. An integer root then forces the residual
constant term, after clearing a single fixed denominator, to be a multiple
of the root. Positivity and the interval conditions are all we use from Near.
-/

namespace Gap364
open MvPolynomial

private theorem clear_values {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ f : σ → ℕ,
      ∃ z : ℤ, (D : ℚ) * eval (fun i => (f i : ℚ)) P = (z : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      refine ⟨c.den, c.pos, fun _ => ⟨c.num, ?_⟩⟩
      rw [eval_C, Rat.den_mul_eq_num]
  | add P Q ihP ihQ =>
      obtain ⟨D, hD, a⟩ := ihP
      obtain ⟨E, hE, b⟩ := ihQ
      refine ⟨D * E, Nat.mul_pos hD hE, ?_⟩
      intro f
      obtain ⟨x, hx⟩ := a f
      obtain ⟨y, hy⟩ := b f
      refine ⟨(E : ℤ) * x + (D : ℤ) * y, ?_⟩
      rw [map_add]
      push_cast
      rw [← hx, ← hy]
      ring
  | mul_X P i ih =>
      obtain ⟨D, hD, a⟩ := ih
      refine ⟨D, hD, ?_⟩
      intro f
      obtain ⟨x, hx⟩ := a f
      refine ⟨x * (f i : ℤ), ?_⟩
      rw [map_mul, eval_X]
      push_cast
      rw [← mul_assoc, hx]

private theorem unit_box_bound {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ B : ℚ, ∀ f : σ → ℚ, (∀ i, |f i| ≤ 1) → |eval f P| ≤ B := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨|c|, fun _ _ => by rw [eval_C]⟩
  | add P Q ihP ihQ =>
      obtain ⟨B, hB⟩ := ihP
      obtain ⟨C, hC⟩ := ihQ
      refine ⟨B+C, fun f hf => ?_⟩
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (hB f hf) (hC f hf))
  | mul_X P i ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B, fun f hf => ?_⟩
      rw [map_mul, eval_X, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf i)).trans (hB f hf)

private theorem binary_scale {d : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (hh : Q.IsHomogeneous d) (x y : ℚ) (hy : y ≠ 0) :
    eval ![x,y] Q = y^d * eval ![x/y,1] Q := by
  have hf : ![x,y] = (fun i => y * (![x/y,1] : Fin 2 → ℚ) i) := by
    funext i
    fin_cases i
    · change x = y * (x/y)
      field_simp
    · change y = y * 1
      rw [mul_one]
  rw [hf, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hh.degree_eq_sum_deg_support hm]
  ring

private theorem finite_chart {d : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (hq : Q ≠ 0) (hh : Q.IsHomogeneous d) :
    Set.Finite {x : ℚ | eval ![x,1] Q = 0} := by
  let F := (MvPolynomial.finSuccEquiv ℚ 1 Q).map (eval ![(1 : ℚ)])
  have hF (x : ℚ) : eval ![x,1] Q = F.eval x :=
    MvPolynomial.eval_eq_eval_mv_eval' ![(1 : ℚ)] x Q
  have hne : F ≠ 0 := by
    intro h
    have hzero : Q * X 1 = 0 := by
      apply (hh.mul (isHomogeneous_X ℚ (1 : Fin 2))).eq_zero_of_forall_eval_eq_zero
      intro f
      rw [map_mul, eval_X]
      by_cases h1 : f 1 = 0
      · rw [h1, mul_zero]
      have he : f = ![f 0,f 1] := by
        funext i
        fin_cases i <;> rfl
      have hq0 : eval ![f 0,f 1] Q = 0 := by
        rw [binary_scale hh _ _ h1, hF, h, Polynomial.eval_zero, mul_zero]
      have : eval f Q = 0 := (congrArg (fun g => eval g Q) he).trans hq0
      rw [this, zero_mul]
    apply hq
    ext m
    rw [← coeff_mul_X m 1 Q, hzero]
    simp
  apply (Polynomial.finite_setOfPred_isRoot hne).subset
  intro x hx
  exact (hF x).symm.trans hx

private theorem cleared_remainder (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n a b : ℕ,
       (F.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) = 0 →
       ∃ z : ℤ, (D : ℚ) * eval ![(a : ℚ),(b : ℚ)] (F.coeff 0) = (n : ℚ) * z := by
  let W := (MvPolynomial.finSuccEquiv ℚ 2).symm F.divX
  obtain ⟨D, hD, hW⟩ := clear_values W
  refine ⟨D, hD, ?_⟩
  intro n a b h
  obtain ⟨z, hz⟩ := hW ![n,a,b]
  have hcast : (fun i => (![n,a,b] i : ℚ)) = ![(n : ℚ),(a : ℚ),(b : ℚ)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcast] at hz
  have hW' : eval ![(n : ℚ),(a : ℚ),(b : ℚ)] W =
      (F.divX.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) := by
    have h0 := MvPolynomial.eval_eq_eval_mv_eval' ![(a : ℚ),(b : ℚ)] (n : ℚ) W
    rw [show MvPolynomial.finSuccEquiv ℚ 2 W = F.divX from
      (MvPolynomial.finSuccEquiv ℚ 2).apply_symm_apply _] at h0
    exact h0
  rw [hW'] at hz
  rw [← Polynomial.X_mul_divX_add F, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] at h
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, ← hz]
  have hcoeff : eval ![(a : ℚ),(b : ℚ)] (F.coeff 0) =
      -((n : ℚ) * (F.divX.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ)) := by
    linarith only [h]
  rw [hcoeff]
  ring

private theorem smallest_coefficient {d : ℕ} (P : MvPolynomial (Fin 3) ℚ)
    (hp : P ≠ 0) (hd : P.IsHomogeneous d) :
    ∃ (r : ℕ) (F : Polynomial (MvPolynomial (Fin 2) ℚ)),
      F.coeff 0 ≠ 0 ∧ (F.coeff 0).IsHomogeneous r ∧
      ∀ n a b : ℕ, 0 < n → eval ![(n : ℚ),(a : ℚ),(b : ℚ)] P = 0 →
        (F.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) = 0 := by
  classical
  let U := MvPolynomial.finSuccEquiv ℚ 2 P
  have hu : U.support.Nonempty := nonempty_support_finSuccEquiv hp
  let i := U.support.min' hu
  have hi : U.coeff i ≠ 0 := Polynomial.mem_support_iff.mp (Finset.min'_mem _ _)
  have hi' : i ≤ d := by
    have h1 := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P i hi
    have h2 := hd.totalDegree_le
    omega
  have hdiv : Polynomial.X ^ i ∣ U := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    by_contra hne
    have hle : i ≤ j := Finset.min'_le _ _ (Polynomial.mem_support_iff.mpr hne)
    exact (not_le_of_gt hj) hle
  obtain ⟨F, hF⟩ := hdiv
  have hc : F.coeff 0 = U.coeff i := by
    rw [hF]
    simpa only [zero_add] using (Polynomial.coeff_X_pow_mul F i 0).symm
  refine ⟨d-i, F, by rwa [hc], ?_, ?_⟩
  · rw [hc]
    exact hd.finSuccEquiv_coeff_isHomogeneous i (d-i) (by omega)
  · intro n a b hn he
    have h0 : (U.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) = 0 :=
      (MvPolynomial.eval_eq_eval_mv_eval' ![(a : ℚ),(b : ℚ)] (n : ℚ) P).symm.trans he
    rw [hF, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_X_pow] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)

theorem exceptional_three {d : ℕ} (P : MvPolynomial (Fin 3) ℚ) (hp : P ≠ 0)
    (hd : P.IsHomogeneous d) :
    ∃ (K : ℝ) (s : Set ℚ), s.Finite ∧
      ∀ n a b : ℕ, Near n a b →
       MvPolynomial.eval ![(n : ℚ), (a : ℚ), (b : ℚ)] P = 0 →
       Real.log n ≤ K * Real.log b ∨ (a : ℚ) / b ∈ s := by
  obtain ⟨r, F, hne, hh, hF⟩ := smallest_coefficient P hp hd
  obtain ⟨D, hD, hrem⟩ := cleared_remainder F
  obtain ⟨B, hB⟩ := unit_box_bound (F.coeff 0)
  obtain ⟨k, hk⟩ := exists_nat_ge ((D : ℚ) * B)
  refine ⟨((k+r : ℕ) : ℝ), _, finite_chart hne hh, ?_⟩
  intro n a b h h0
  have hb : 0 < b := by have := h.hb; omega
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  have hn := h.hn
  by_cases hx : eval ![(a : ℚ)/b,1] (F.coeff 0) = 0
  · exact Or.inr hx
  left
  obtain ⟨z, hz⟩ := hrem n a b (hF n a b hn h0)
  rw [binary_scale hh _ _ hbq.ne'] at hz
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero, mul_zero] at hz
    exact (mul_ne_zero (by positivity) (mul_ne_zero (by positivity) hx)) hz
  have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
  have hz2 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast hz1
  have hbox : |eval ![(a : ℚ)/b,1] (F.coeff 0)| ≤ B := by
    apply hB
    intro j
    fin_cases j
    · change |(a : ℚ)/b| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one hbq).mpr (by exact_mod_cast h.hab.le)
    · change |(1 : ℚ)| ≤ 1
      simp
  have hnk : (n : ℚ) ≤ (b : ℚ) ^ (k+r) := by
    calc
      (n : ℚ) ≤ (n : ℚ) * |(z : ℚ)| := le_mul_of_one_le_right (by positivity) hz2
      _ = |(n : ℚ) * z| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℚ) from Nat.cast_nonneg n)]
      _ = ((D : ℚ) * |eval ![(a : ℚ)/b,1] (F.coeff 0)|) * (b : ℚ)^r := by
        rw [← hz, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (D : ℚ) from Nat.cast_nonneg D),
          abs_of_nonneg (pow_nonneg hbq.le _)]
        ring
      _ ≤ ((D : ℚ) * B) * (b : ℚ)^r := by gcongr
      _ ≤ (k : ℚ) * (b : ℚ)^r := by gcongr
      _ ≤ (b : ℚ)^k * (b : ℚ)^r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hkb : k ≤ b ^ k := k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h.hb k)
        exact_mod_cast hkb
      _ = (b : ℚ) ^ (k+r) := (pow_add _ _ _).symm
  have hnr : (n : ℝ) ≤ (b : ℝ)^(k+r) := by exact_mod_cast hnk
  simpa only [Real.log_pow] using Real.log_le_log (by positivity : 0 < (n : ℝ)) hnr

end Gap364

#print axioms Gap364.exceptional_three

-- Source unit GapCases.lean
/-!
Closing both exceptional polynomials, including horizontal rational directions.
The statements below isolate the two precise real-logarithm estimates needed.
-/
namespace Gap364

open MvPolynomial

def GenericEstimate : Prop :=
  ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
    ∃ C : ℝ, ∀ n a b : ℕ, Near n a b →
      eval ![(n : ℚ), (a : ℚ), (b : ℚ)] P ≠ 0 →
      Real.log n ≤ 16 * Real.log b + C

def SlopeEstimate : Prop :=
  ∀ r m : ℕ, 0 < r → r < m →
    ∃ (d : ℕ) (P : MvPolynomial (Fin 2) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ n t : ℕ, Near n (r*t) (m*t) →
        eval ![(n : ℚ), (t : ℚ)] P ≠ 0 →
        Real.log n ≤ 20 * Real.log ((m*t : ℕ) : ℝ) + C

private lemma absorb_constant (A C : ℝ) :
    ∃ K : ℝ, ∀ b : ℕ, 2 ≤ b → A * Real.log b + C ≤ K * Real.log b := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + |C| / Real.log 2, ?_⟩
  intro b hb
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ b by exact_mod_cast hb))
    (div_nonneg (abs_nonneg C) ht.le)
  rw [div_mul_cancel₀ _ ht.ne'] at h
  rw [add_mul]
  linarith only [le_abs_self C, h]

private lemma logb {n a b : ℕ} (h : Near n a b) : 0 ≤ Real.log b := by
  have hb := h.hb
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ b by omega)

private lemma one_direction (hs : SlopeEstimate) (q : ℚ) :
    ∃ K : ℝ, ∀ n a b : ℕ, Near n a b → (a : ℚ) / b = q →
      Real.log n ≤ K * Real.log b := by
  by_cases hq : 0 < q ∧ q < 1
  · obtain ⟨r,m,hr,hrm,par⟩ := ratio_param q hq.1 hq.2
    obtain ⟨_,P,hp,hd,C,hC⟩ := hs r m hr hrm
    obtain ⟨K₁,h₁⟩ := exceptional_two P hp hd
    obtain ⟨K₂,h₂⟩ := absorb_constant 20 C
    refine ⟨max K₁ K₂, ?_⟩
    intro n a b h hq'
    obtain ⟨t,ht,ha,hb⟩ := par a b h.ha h.hab hq'
    subst a
    subst b
    by_cases exc : eval ![(n : ℚ), (t : ℚ)] P = 0
    · have htm := Nat.le_mul_of_pos_left t (hr.trans hrm)
      exact (h₁ n t (m*t) h.hn ht htm h.hb exc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (logb h))
    · exact ((hC n t h exc).trans (h₂ _ h.hb)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (logb h))
  · refine ⟨0, ?_⟩
    intro n a b h he
    have ha := h.ha
    have hab := h.hab
    have hb : (0 : ℚ) < b := by exact_mod_cast (ha.trans hab)
    apply False.elim
    apply hq
    rw [← he]
    exact ⟨div_pos (by positivity) hb, (div_lt_one hb).mpr (by exact_mod_cast hab)⟩

/-- An exceptional direction uses its own polynomial and constant. Only
finitely many directions ever have to be combined. -/
theorem close_cases (hg : GenericEstimate) (hs : SlopeEstimate) : LogBound := by
  classical
  obtain ⟨_,P,hp,hd,C,hC⟩ := hg
  obtain ⟨K₁,s,hsfin,h₁⟩ := exceptional_three P hp hd
  obtain ⟨K₂,h₂⟩ := absorb_constant 16 C
  choose f hf using one_direction hs
  obtain ⟨K₃,h₃⟩ := (hsfin.image f).bddAbove
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro n a b h
  have hg0 : K₁ ≤ max (max K₁ K₂) K₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hg1 : K₂ ≤ max (max K₁ K₂) K₃ := (le_max_right _ _).trans (le_max_left _ _)
  by_cases exc : eval ![(n : ℚ),(a : ℚ),(b : ℚ)] P = 0
  · rcases h₁ n a b h exc with home | dir
    · exact home.trans (mul_le_mul_of_nonneg_right hg0 (logb h))
    · have hk : f ((a : ℚ) / b) ≤ K₃ := h₃ (Set.mem_image_of_mem f dir)
      exact (hf _ n a b h rfl).trans
        (mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) (logb h))
  · exact ((hC n a b h exc).trans (h₂ _ h.hb)).trans
      (mul_le_mul_of_nonneg_right hg1 (logb h))

end Gap364

#print axioms Gap364.close_cases

-- Source unit GapMean.lean
/-!
Two height comparisons over the rationals. The second is a lower bound
for the mean of the local linear-form losses. The selected frame may
vary with the place.
-/

namespace Gap364

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

private theorem abv_nat_at_infinity (v : Place ℚ) (hv : v.IsInf) (n : ℕ) :
    v.abv (n : ℚ) = (n : ℝ) := by
  cases v with
  | inf w =>
    change w (n : ℚ) = (n : ℝ)
    exact w.map_natCast n
  | fin w => exact (Place.not_isInf_fin w hv).elim

/-- The logarithmic projective height of a tuple of positive integers at most N
is at most log N, even if the coordinates have a common factor. -/
theorem height_upper {ι : Type} [Fintype ι] {N : ℕ} (hn : 0 < N) {A : ι → ℚ}
    (ha : ∀ i, ∃ k : ℕ, A i = (k : ℚ) ∧ 0 < k ∧ k ≤ N) :
    projectiveHeight A ≤ Real.log N := by
  apply (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range A)).le
    (Gauge.hasMean_arch (Real.log N))
  intro v
  by_cases hv : v.IsInf
  · rw [Gauge.arch_eq hv]
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
    have hmax : v.abvMax A ≤ (N : ℝ) := by
      apply v.abvMax_le hN.le
      intro i
      obtain ⟨k, heq, _, hk⟩ := ha i
      rw [heq, abv_nat_at_infinity v hv k]
      exact_mod_cast hk
    -- Include an empty tuple, for which the sup is zero.
    rcases (v.abvMax_nonneg A).eq_or_lt with hz | hpos
    · rw [← hz, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)
    exact Real.log_le_log hpos hmax
  · rw [Gauge.arch_eq_zero hv]
    refine Real.log_nonpos (v.abvMax_nonneg A) (v.abvMax_le zero_le_one ?_)
    intro i
    obtain ⟨k, heq, _, _⟩ := ha i
    rw [heq]
    exact (v.isNonarchimedean hv).apply_natCast_le_one (by simp) (by simp)

/-- The archimedean product is u. At finite places the absolute value of
the product is at most |w|/|d|. The product formula turns these local
estimates into an additive saving log w - log d - log u. -/
theorem frame_lower {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ℚ) (ha : ∀ i, A i ≠ 0) (sel : Place ℚ → κ → ι)
    (u d w : ℕ) (hu : 0 < u) (hd : 0 < d) (hw : 0 < w)
    (hinf : ∀ v : Place ℚ, v.IsInf → ∏ i, A (sel v i) = (u : ℚ))
    (hfin : ∀ v : Place ℚ, ¬v.IsInf →
      v.abv (∏ i, A (sel v i)) * v.abv (d : ℚ) ≤ v.abv (w : ℚ)) :
    (Fintype.card κ : ℝ) * projectiveHeight A + Real.log w - Real.log d - Real.log u ≤
      Gauge.mean (fun v => ∑ i, lam A v (sel v i)) := by
  have hm := (((OAI.NumberTheory.ABC.hasMean_projectiveHeight
    (Set.finite_range A)).const_mul (Fintype.card κ : ℝ)).add
    (Gauge.hasMean_arch (Real.log w - Real.log d - Real.log u))).add
    ((Gauge.hasMean_log (P := Place ℚ) (d : ℚ)).sub (Gauge.hasMean_log (w : ℚ)))
  have lhs : (Fintype.card κ : ℝ) * projectiveHeight A +
      Real.log w - Real.log d - Real.log u =
      (Fintype.card κ : ℝ) * projectiveHeight A +
      (Real.log w - Real.log d - Real.log u) + ((0 : ℝ) - 0) := by ring
  rw [lhs]
  apply hm.le (light_sum_lam A sel).hasMean
  intro v
  have hp : (∑ i, Real.log (v.abv (A (sel v i)))) =
      Real.log (v.abv (∏ i, A (sel v i))) := by
    rw [map_prod, Real.log_prod (fun i _ => (v.abv.pos (ha (sel v i))).ne')]
  simp only [Gauge.abv_place, lam, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hp]
  by_cases hv : v.IsInf
  · rw [Gauge.arch_eq hv, hinf v hv, abv_nat_at_infinity v hv d,
      abv_nat_at_infinity v hv w, abv_nat_at_infinity v hv u]
    exact le_of_eq (by ring)
  · rw [Gauge.arch_eq_zero hv]
    have hprod : 0 < v.abv (∏ i, A (sel v i)) :=
      v.abv.pos (Finset.prod_ne_zero_iff.mpr fun i _ => ha (sel v i))
    have hd' : 0 < v.abv (d : ℚ) := v.abv.pos (Nat.cast_ne_zero.mpr hd.ne')
    have hs := Real.log_le_log (mul_pos hprod hd') (hfin v hv)
    rw [Real.log_mul hprod.ne' hd'.ne'] at hs
    linarith only [hs]

end Gap364

-- Source unit GapRad.lean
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

-- Source unit GapGenericData.lean
/-!
Two choices of three coordinates, related by an integral unimodular matrix.
The place at infinity uses (n,a,b), all finite places use (n,n+a,n+b).
-/
namespace Gap364.Generic

noncomputable section

def vals (n a b : ℕ) : Fin 5 → ℚ :=
  ![(n : ℚ), (a : ℚ), (b : ℚ), ((n+a : ℕ) : ℚ), ((n+b : ℕ) : ℚ)]

def frame : Bool → Fin 3 → Fin 5
  | false => ![0,1,2]
  | true  => ![0,3,4]

def shear : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![1,0,0; -1,1,0; -1,0,1], !![1,0,0; 1,1,0; 1,0,1],
    by simp [Matrix.one_fin_three],
    by simp [Matrix.one_fin_three]⟩

def changeMat : Bool → (Matrix (Fin 3) (Fin 3) ℤ)ˣ
  | false => 1
  | true => shear

theorem base_eq (n a b : ℕ) :
    vals n a b ∘ frame false = ![(n : ℚ), (a : ℚ), (b : ℚ)] := by
  funext i
  fin_cases i <;> rfl

theorem relation (n a b : ℕ) (j : Bool) :
    ((changeMat j).val.map (Int.castRingHom ℚ)).mulVec
        (vals n a b ∘ frame j) = vals n a b ∘ frame false := by
  cases j
  · simp [changeMat]
  · funext i
    fin_cases i <;>
      simp [changeMat, shear, frame, vals, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem prod0 (n a b : ℕ) :
    (∏ i, vals n a b (frame false i)) = ((n*a*b : ℕ) : ℚ) := by
  rw [Fin.prod_univ_three]
  simp only [Nat.cast_mul]
  rfl

theorem prod1 (n a b : ℕ) :
    (∏ i, vals n a b (frame true i)) = ((n*(n+a)*(n+b) : ℕ) : ℚ) := by
  rw [Fin.prod_univ_three]
  simp only [Nat.cast_mul]
  rfl

theorem entries {n a b : ℕ} (h : Near n a b) (i : Fin 5) :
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

theorem numeric {n a b : ℕ} (h : Near n a b)
    {X Y R C : ℝ}
    (lower : 3*X + Real.log ((n*(n+a)*(n+b) : ℕ) : ℝ)
      - Real.log ((1 : ℕ) : ℝ) - Real.log ((n*a*b : ℕ) : ℝ) ≤ Y)
    (upper : Y ≤ (3+1/4 : ℝ) * X + R + C)
    (height : X ≤ Real.log ((n+b : ℕ) : ℝ))
    (radical : R ≤ (3/2 : ℝ) * Real.log ((n+b : ℕ) : ℝ) + 2 * Real.log b) :
    Real.log n ≤ 16 * Real.log b + (7 * Real.log 2 + 4 * C) := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hab := h.hab
  have hbn := h.hbn
  have mono (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
      Real.log x ≤ Real.log y :=
    Real.log_le_log (by positivity) (by exact_mod_cast hxy)
  have log_upper : Real.log ((n+b : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show n+b ≤ n*2 by omega)
  have hb' : 0 < b := by omega
  simp only [Nat.cast_mul, Nat.cast_one, Real.log_one] at lower
  repeat rw [Real.log_mul (by positivity) (by positivity)] at lower
  linarith only [lower, upper, height, radical, log_upper,
    mono n (n+a) hn (by omega), mono n (n+b) hn (by omega), mono a b ha hab.le]

end
end Gap364.Generic

-- Source unit GapGeneric.lean
/-!
Apply the linear forms bound to the rational 5-tuple (n,a,b,n+a,n+b).
The exceptional homogeneous polynomial is fixed before n,a,b vary.
-/
namespace Gap364

open MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Generic

theorem generic_frames {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    GenericEstimate := by
  classical
  obtain ⟨_, applyForms⟩ := forms (Fin 3) Bool
  obtain ⟨P,hp,hd,allP⟩ :=
    applyForms (Fin 5) frame false changeMat 18000 (by norm_num)
  obtain ⟨C,bound⟩ := allP 1 (by norm_num)
  refine ⟨_,P,hp,hd,7 * Real.log 2 + 4 * (C * cost 1 ℚ),?_⟩
  intro n a b h he
  have hn := h.hn
  have ha := h.ha
  have hb : 0 < b := h.ha.trans h.hab
  have hnz : ∀ i, vals n a b i ≠ 0 := by
    intro i
    obtain ⟨k,hk,hpos,_,_⟩ := entries h i
    rw [hk]
    positivity
  have hX : projectiveHeight (vals n a b) ≤ Real.log ((n+b : ℕ) : ℝ) := by
    apply height_upper (by positivity)
    intro i
    obtain ⟨k,hk,hpos,hsize,_⟩ := entries h i
    exact ⟨k,hk,hpos,hsize⟩
  have hR := rad_upper h hnz (by
    intro i
    obtain ⟨k,hk,_,_,hdvd⟩ := entries h i
    exact ⟨k,hk,hdvd⟩)
  have hbase : aeval (vals n a b ∘ frame false) P ≠ 0 := by
    rw [base_eq, aeval_eq_eval]
    exact he
  let s : Place ℚ → Bool := fun v => if v.IsInf then false else true
  have lo := frame_lower (vals n a b) hnz (fun v => frame (s v))
    (n*a*b) 1 (n*(n+a)*(n+b))
    (by positivity) (by norm_num) (by positivity)
    (by
      intro v hv
      simp only [s, ite_eq_left hv]
      exact prod0 n a b)
    (by
      intro v hv
      simp only [s, ite_eq_right hv, prod1, Nat.cast_one, map_one, mul_one]
      exact le_rfl)
  have up := bound ℚ (vals n a b) hbase hnz (relation n a b) s
  have hfac : factor (Fin 3) (Fin 5) 18000 = (3+1/4 : ℝ) := by
    norm_num [factor]
  rw [hfac] at up
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at lo
  apply numeric h _ up hX hR
  simpa only [Nat.cast_one] using lo

end Gap364
#print axioms Gap364.generic_frames

-- Source unit GapFixed.lean
/-!
The exceptional-slope part of the Erdős 364 strong bound.
A fixed slope allows three integral shears, whose coefficients are fixed
before applying the uniform linear forms inequality. We choose a frame
separately at each finite place. No coprimality hypothesis is needed.
-/
namespace Gap364

open MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

noncomputable section

private def ffA (n t a b : ℕ) : Fin 4 → ℚ :=
  ![(n : ℚ), (t : ℚ), ((n+a : ℕ) : ℚ), ((n+b : ℕ) : ℚ)]

private def ffIdx : Fin 3 → Fin 2 → Fin 4 :=
  ![![0, 1], ![2, 1], ![3, 1]]

private def ffShear (k : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨!![1, -(k : ℤ); 0, 1], !![1, (k : ℤ); 0, 1],
   by simp [Matrix.one_fin_two],
   by simp [Matrix.one_fin_two]⟩

private def ffM (r m : ℕ) : Fin 3 → (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ![ffShear 0, ffShear r, ffShear m]

private theorem ff_relation (n t r m : ℕ) (j : Fin 3) :
    ((ffM r m j).val.map (Int.castRingHom ℚ)).mulVec
        (ffA n t (r*t) (m*t) ∘ ffIdx j) =
      ffA n t (r*t) (m*t) ∘ ffIdx 0 := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [ffM, ffShear, ffA, ffIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- One endpoint's norm times the product of the norms of the three
differences is no larger than the product of the endpoint norms. -/
private theorem ff_min {x y z a b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (a1 : a ≤ 1) (b1 : b ≤ 1) (c1 : c ≤ 1)
    (aa : a ≤ max x y) (bb : b ≤ max x z) (cc : c ≤ max y z) :
    x * (a*b*c) ≤ x*y*z ∨ y * (a*b*c) ≤ x*y*z ∨ z * (a*b*c) ≤ x*y*z := by
  have one (u v w i j k : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hj : 0 ≤ j) (hk : 0 ≤ k)
      (hiv : i ≤ v) (hjw : j ≤ w) (hk1 : k ≤ 1) :
      u * (i*j*k) ≤ u*v*w := by
    calc
      u * (i*j*k) ≤ u*(v*w*1) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hiv hjw hj hv) hk1 hk
            (mul_nonneg hv (hj.trans hjw))) hu
      _ = u*v*w := by ring
  have first (hxy : x ≤ y) (hxz : x ≤ z) : x * (a*b*c) ≤ x*y*z := by
    exact one x y z a b c hx hy hb hc (aa.trans (max_le hxy le_rfl))
      (bb.trans (max_le hxz le_rfl)) c1
  have second (hyx : y ≤ x) (hyz : y ≤ z) : y * (a*b*c) ≤ x*y*z := by
    calc
      y * (a*b*c) = y * (a*c*b) := by ring
      _ ≤ y*x*z := one y x z a c b hy hx hc hb
        (aa.trans (max_le le_rfl hyx)) (cc.trans (max_le hyz le_rfl)) b1
      _ = x*y*z := by ring
  have third (hzx : z ≤ x) (hzy : z ≤ y) : z * (a*b*c) ≤ x*y*z := by
    calc
      z * (a*b*c) = z * (b*c*a) := by ring
      _ ≤ z*x*y := one z x y b c a hz hx hc ha
        (bb.trans (max_le le_rfl hzx)) (cc.trans (max_le le_rfl hzy)) a1
      _ = x*y*z := by ring
  rcases le_total x y with hxy | hyx
  · rcases le_total x z with hxz | hzx
    · exact .inl (first hxy hxz)
    · exact .inr (.inr (third hzx (hzx.trans hxy)))
  · rcases le_total y z with hyz | hzy
    · exact .inr (.inl (second hyx hyz))
    · exact .inr (.inr (third (hzy.trans hyx) hzy))

private theorem ff_finite (v : Place ℚ) (hv : ¬v.IsInf) (n t a b : ℕ) (hab : a < b) :
    ∃ j : Fin 3, v.abv (∏ i, ffA n t a b (ffIdx j i)) *
      v.abv ((a*b*(b-a) : ℕ) : ℚ) ≤ v.abv ((t*n*(n+a)*(n+b) : ℕ) : ℚ) := by
  have ultra := v.isNonarchimedean hv
  have small (k : ℕ) : v.abv (k : ℚ) ≤ 1 :=
    ultra.apply_natCast_le_one (by simp) (map_one v.abv)
  have diff (x y d : ℕ) (he : x+d=y) :
      v.abv (d : ℚ) ≤ max (v.abv (x : ℚ)) (v.abv (y : ℚ)) := by
    have e : (d : ℚ) = -(x : ℚ) + (y : ℚ) := by
      rw [← he, Nat.cast_add]
      ring
    rw [e]
    exact (ultra _ _).trans (max_le_max (le_of_eq (v.abv.map_neg _)) le_rfl)
  have finish (u : ℕ) (h : v.abv (u : ℚ) *
      (v.abv (a : ℚ) * v.abv (b : ℚ) * v.abv ((b-a : ℕ) : ℚ)) ≤
      v.abv (n : ℚ) * v.abv ((n+a : ℕ) : ℚ) * v.abv ((n+b : ℕ) : ℚ)) :
      v.abv ((u : ℚ) * (t : ℚ)) * v.abv ((a*b*(b-a) : ℕ) : ℚ) ≤
        v.abv ((t*n*(n+a)*(n+b) : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, map_mul]
    convert mul_le_mul_of_nonneg_left h (v.abv.nonneg (t : ℚ)) using 1 <;> ring
  rcases ff_min (v.abv.nonneg (n : ℚ)) (v.abv.nonneg ((n+a : ℕ) : ℚ))
      (v.abv.nonneg ((n+b : ℕ) : ℚ)) (v.abv.nonneg (a : ℚ))
      (v.abv.nonneg (b : ℚ)) (v.abv.nonneg ((b-a : ℕ) : ℚ))
      (small a) (small b) (small (b-a)) (diff n (n+a) a rfl) (diff n (n+b) b rfl)
      (diff (n+a) (n+b) (b-a) (by omega)) with h | h | h
  · refine ⟨0, ?_⟩
    rw [Fin.prod_univ_two]
    exact finish n h
  · refine ⟨1, ?_⟩
    rw [Fin.prod_univ_two]
    exact finish (n+a) h
  · refine ⟨2, ?_⟩
    rw [Fin.prod_univ_two]
    exact finish (n+b) h

private theorem ff_select (n t a b : ℕ) (hab : a < b) :
    ∃ s : Place ℚ → Fin 3,
      (∀ v : Place ℚ, v.IsInf →
        ∏ i, ffA n t a b (ffIdx (s v) i) = ((n*t : ℕ) : ℚ)) ∧
      (∀ v : Place ℚ, ¬v.IsInf → v.abv (∏ i, ffA n t a b (ffIdx (s v) i)) *
        v.abv ((a*b*(b-a) : ℕ) : ℚ) ≤ v.abv ((t*n*(n+a)*(n+b) : ℕ) : ℚ)) := by
  classical
  let s : Place ℚ → Fin 3 := fun v =>
    if h : v.IsInf then 0 else (ff_finite v h n t a b hab).choose
  refine ⟨s, ?_, ?_⟩
  · intro v hv
    simp only [s, dite_eq_left hv, Fin.prod_univ_two, Nat.cast_mul]
    rfl
  · intro v hv
    simp only [s, dite_eq_right hv]
    exact (ff_finite v hv n t a b hab).choose_spec

private theorem ff_numeric {n t a b : ℕ} (h : Near n a b) (ht : 0 < t)
    {X Y Z C : ℝ}
    (lo : 2*X + Real.log ((t*n*(n+a)*(n+b) : ℕ) : ℝ) -
      Real.log ((a*b*(b-a) : ℕ) : ℝ) - Real.log ((n*t : ℕ) : ℝ) ≤ Y)
    (up : Y ≤ (2+1/4 : ℝ)*X + Z + C)
    (hX : X ≤ Real.log ((n+b : ℕ) : ℝ))
    (hZ : Z ≤ (3/2 : ℝ)*Real.log ((n+b : ℕ) : ℝ) + 2*Real.log b) :
    Real.log n ≤ 20*Real.log b + (7*Real.log 2 + 4*C) := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hab := h.hab
  have hba : 0 < b-a := Nat.sub_pos_of_lt hab
  have hbn := h.hbn
  have mono (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      Real.log u ≤ Real.log v :=
    Real.log_le_log (by positivity) (by exact_mod_cast huv)
  have upper : Real.log ((n+b : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (show n+b ≤ n*2 by omega)
  simp only [Nat.cast_mul] at lo
  repeat rw [Real.log_mul (by positivity) (by positivity)] at lo
  linarith only [lo, up, hX, hZ, upper, mono n (n+a) hn (by omega),
    mono n (n+b) hn (by omega), mono a b ha hab.le, mono (b-a) b hba (by omega)]

private theorem ff_input (n t a b : ℕ) (h : Near n a b) (ht : 0 < t) (hta : t ≤ a)
    (htd : t ∣ a) :
    (∀ i, ffA n t a b i ≠ 0) ∧
    projectiveHeight (ffA n t a b) ≤ Real.log ((n+b : ℕ) : ℝ) ∧
    radical (ffA n t a b) ≤ (3/2 : ℝ)*Real.log ((n+b : ℕ) : ℝ) + 2*Real.log b := by
  have hn := h.hn
  have hab := h.hab
  have ha : ∀ i, ffA n t a b i ≠ 0 := by
    intro i
    fin_cases i
    · change (n : ℚ) ≠ 0
      positivity
    · change (t : ℚ) ≠ 0
      positivity
    · change ((n+a : ℕ) : ℚ) ≠ 0
      positivity
    · change ((n+b : ℕ) : ℚ) ≠ 0
      positivity
  refine ⟨ha, height_upper (N := n+b) (by omega) ?_, rad_upper h ha ?_⟩
  · intro i
    fin_cases i
    · exact ⟨n, rfl, hn, by omega⟩
    · exact ⟨t, rfl, ht, by omega⟩
    · exact ⟨n+a, rfl, by omega, by omega⟩
    · exact ⟨n+b, rfl, by omega, le_rfl⟩
  · intro i
    fin_cases i
    · refine ⟨n, rfl, (n+a)*(n+b)*a*b, ?_⟩
      ring
    · refine ⟨t, rfl, htd.trans ?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · refine ⟨n+a, rfl, n*(n+b)*a*b, ?_⟩
      ring
    · refine ⟨n+b, rfl, n*(n+a)*a*b, ?_⟩
      ring

theorem fixed_frames {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg)
    (r m : ℕ) (hr : 0 < r) (hrm : r < m) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin 2) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
    ∃ C : ℝ, ∀ n t : ℕ, Near n (r*t) (m*t) →
      MvPolynomial.eval ![(n : ℚ), (t : ℚ)] P ≠ 0 →
      Real.log n ≤ 20 * Real.log ((m*t : ℕ) : ℝ) + C := by
  obtain ⟨_, applyForms⟩ := forms (Fin 2) (Fin 3)
  obtain ⟨P, hp, hd, allP⟩ := applyForms (Fin 4) ffIdx 0 (ffM r m) 6400 (by norm_num)
  obtain ⟨C, bound⟩ := allP 1 (by norm_num)
  refine ⟨_, P, hp, hd, 7 * Real.log 2 + 4 * (C * cost 1 ℚ), ?_⟩
  intro n t h hP
  have ht : 0 < t := by
    have ha := h.ha
    by_contra ht0
    have : t = 0 := by omega
    simp [this] at ha
  have hta : t ≤ r*t := Nat.le_mul_of_pos_left _ hr
  obtain ⟨ha, hX, hZ⟩ := ff_input n t (r*t) (m*t) h ht hta (dvd_mul_left _ _)
  obtain ⟨s, si, sf⟩ := ff_select n t (r*t) (m*t) h.hab
  have hx : ffA n t (r*t) (m*t) ∘ ffIdx 0 = ![(n : ℚ), (t : ℚ)] := by
    funext i
    fin_cases i <;> rfl
  have hp' : MvPolynomial.aeval (ffA n t (r*t) (m*t) ∘ ffIdx 0) P ≠ 0 := by
    rw [hx, MvPolynomial.aeval_eq_eval]
    exact hP
  have hn := h.hn
  have hba := Nat.sub_pos_of_lt h.hab
  have hm : 0 < m := hr.trans hrm
  have lo := frame_lower (ffA n t (r*t) (m*t)) ha (fun v => ffIdx (s v))
    (n*t) (r*t*(m*t)*(m*t-r*t)) (t*n*(n+r*t)*(n+m*t))
    (by positivity) (by positivity) (by positivity) si sf
  have up := bound ℚ (ffA n t (r*t) (m*t)) hp' ha (ff_relation n t r m) s
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at lo
  have hfac : factor (Fin 2) (Fin 4) 6400 = (2+1/4 : ℝ) := by
    norm_num [factor]
  rw [hfac] at up
  exact ff_numeric h ht lo up hX hZ

end
end Gap364

#print axioms Gap364.fixed_frames

-- Source unit GapApplication.lean
/-!
Both frame estimates, with their exceptional sets, applied under exactly
the uniform forms interface. The next module supplies the proven bound.
-/
namespace Gap364
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem apply_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    LogBound :=
  close_cases (generic_frames forms) (fixed_frames forms)

theorem strong_of_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
      Nat.nth Nat.Powerful (k + 2) - Nat.nth Nat.Powerful k >
        (Nat.nth Nat.Powerful k : ℝ) ^ c :=
  finish (apply_forms forms)

end Gap364

#print axioms Gap364.apply_forms
#print axioms Gap364.strong_of_forms

-- Source unit GapStrong.lean
/-!
The primary result for Erdős 364 strong. The only deep input used here is
LinearForms.uniformFormsBound. No theorem from Formal Conjectures is an input.
-/
namespace Gap364
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem log_bound : LogBound :=
  apply_forms uniformFormsBound

theorem all_powerful_triples :
    ∃ (c : ℝ) (_h : c > 0), ∀ n a b : ℕ, 0 < a → a < b →
      n.Powerful → (n+a).Powerful → (n+b).Powerful →
      (n : ℝ) ^ c < (b : ℝ) :=
  all_shifts_of_logBound log_bound

end Gap364

open Nat
namespace Erdos364

theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c :=
  Gap364.finish Gap364.log_bound

end Erdos364

#print axioms OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound
#print axioms Gap364.log_bound
#print axioms Gap364.all_powerful_triples
#print axioms Erdos364.erdos_364.variants.strong
#print Erdos364.erdos_364.variants.strong
