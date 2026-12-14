import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Valuation.Basic

/-!
# A critical value bound and transfer of strict adjoints

Valuations are multiplicative. The only residual characteristic requirement is
that every positive integer has value one.
-/
open Polynomial

namespace MO21003

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

/-- Inside the distance to the nearest zero, the constant coefficient dominates. -/
theorem coeff_bound_of_roots {q : K[X]} (hq : q.Splits) (ρ : Γ)
    (h : ∀ a, q.eval a = 0 → ρ ≤ v a) :
    ∀ n : ℕ, v (q.coeff n) * ρ ^ n ≤ v (q.eval 0) := by
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp hq
  rw [hm] at h ⊢
  clear hm hq
  induction m using Multiset.induction_on with
  | empty =>
    rintro (_ | n) <;> simp [coeff_C]
  | cons a m ih =>
    let p := C q.leadingCoeff * (m.map fun x => X - C x).prod
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm] at h ⊢
    change (∀ x, eval x ((X - C a) * p) = 0 → ρ ≤ v x) at h
    change ∀ n, v (((X - C a) * p).coeff n) * ρ ^ n ≤ v (eval 0 ((X - C a) * p))
    have ha := h a (by simp)
    have hp : ∀ n, v (p.coeff n) * ρ ^ n ≤ v (p.eval 0) :=
      ih (fun x hx => h x (by rw [eval_mul, hx, mul_zero]))
    rintro (_ | n)
    · simp [coeff_zero_eq_eval_zero]
    rw [coeff_X_sub_C_mul, eval_mul, eval_sub, eval_X, eval_C, zero_sub, v.map_mul, v.map_neg]
    apply le_trans (mul_le_mul_left (v.map_sub _ _) _)
    rw [← max_mul_mul_right]
    refine max_le ?_ ?_
    · rw [pow_succ, ← mul_assoc, mul_comm (v a)]
      exact (mul_le_mul_left (hp n) ρ).trans (mul_le_mul_right ha _)
    · rw [v.map_mul, mul_assoc]
      exact mul_le_mul_right (hp _) _

variable (hnat : ∀ n : ℕ, 0 < n → v (n : K) = 1)

include hnat in
/-- With no closer critical point, the derivative at a root controls the evaluation. -/
theorem eval_bound_of_critical_distances {p : K[X]} (hs : p.derivative.Splits)
    {r : K} (hr : p.eval r = 0) (z : K)
    (hd : ∀ a, p.derivative.eval a = 0 → v (z - r) ≤ v (a - r)) :
    v (p.eval z) ≤ v (p.derivative.eval r) * v (z - r) := by
  let q := p.comp (X + C r)
  have hzero : q.eval 0 = 0 := by simp [q, eval_comp, hr]
  have hder : q.derivative = p.derivative.comp (X + C r) := by
    simp [q, derivative_comp]
  have hcoeff := coeff_bound_of_roots v (hs.comp_X_add_C r) (v (z - r)) (by
    intro a ha
    rw [eval_comp, eval_add, eval_X, eval_C] at ha
    simpa using hd (a + r) ha)
  rw [← hder] at hcoeff
  have heval : p.eval z = q.eval (z - r) := by simp [q, eval_comp]
  rw [heval, eval_eq_sum_range, Finset.sum_range_succ', coeff_zero_eq_eval_zero,
    hzero, zero_mul, add_zero]
  apply v.map_sum_le
  intro n _
  have h := hcoeff n
  rw [coeff_derivative, v.map_mul, ← Nat.cast_succ, hnat _ (Nat.succ_pos n), mul_one,
    hder, eval_comp, eval_add, eval_X, eval_C, zero_add] at h
  rw [v.map_mul, v.map_pow, pow_succ, ← mul_assoc]
  exact mul_le_mul_left h _

include hnat in
/-- If the value at the comparison point is no larger than any critical value,
a root cannot be too close to the comparison point relative to its derivative.
We use the closest point among the critical points and the comparison point. -/
theorem root_separation_of_critical_values {p : K[X]} (hs : p.derivative.Splits)
    {r : K} (hr : p.eval r = 0) (w : K)
    (hc : ∀ a, p.derivative.eval a = 0 → v (p.eval w) ≤ v (p.eval a)) :
    v (p.eval w) ≤ v (p.derivative.eval r) * v (w - r) := by
  classical
  by_cases hder : p.derivative = 0
  · have h := hc r (by rw [hder, eval_zero])
    rw [hr, v.map_zero] at h
    exact h.trans zero_le
  let S := insert w p.derivative.roots.toFinset
  obtain ⟨z, hz, hzmin⟩ := S.exists_min_image (fun a => v (a - r)) (Finset.insert_nonempty ..)
  have hval : v (p.eval w) ≤ v (p.eval z) := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    exact hc z ((mem_roots hder).mp (Multiset.mem_toFinset.mp hz))
  refine hval.trans ((eval_bound_of_critical_distances v hnat hs hr z ?_).trans ?_)
  · intro a ha
    exact hzmin _ (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots hder).mpr ha)))
  · exact mul_le_mul_right (hzmin _ (Finset.mem_insert_self ..)) _

#print axioms root_separation_of_critical_values

/-- The strict inequality after clearing the derivative denominator. -/
def StrictAdjoint (s : K) (P p : K[X]) : Prop :=
  ∀ w, p.eval w = 0 → v (s * P.eval w) < v (p.derivative.eval w)

/-- Partial fractions transfer the strict bound to an arbitrary evaluation point.
The scaling factor `B` allows use in the final local pole estimate as well. -/
theorem StrictAdjoint.eval_bound {s : K} {P p : K[X]}
    (hadj : StrictAdjoint v s P p)
    (hp : p.Splits) (hm : p.Monic) (hs : p.Separable)
    (hd : P.degree < p.degree)
    {r : K} (hr : p.eval r ≠ 0)
    {B : Γ} (hB : 0 < B)
    (h : ∀ w, p.eval w = 0 → v (p.eval r) ≤ B * v (w - r)) :
    v (s * P.eval r) < B := by
  classical
  let S : Finset K := ⟨p.roots, nodup_roots hs⟩
  have hnod : Lagrange.nodal S id = p := (hp.eq_prod_roots_of_monic hm).symm
  have hw : ∀ i ∈ S, p.eval i = 0 := fun _ hi => (mem_roots hm.ne_zero).mp hi
  have hrw : ∀ i ∈ S, r ≠ id i := fun i hi he => hr (he.symm ▸ hw i hi)
  have hinj : Set.InjOn id (S : Set K) := Set.injOn_id _
  have hdeg : P.degree < S.card := hd.trans_eq (hp.degree_eq_card_roots hm.ne_zero)
  have heval := congrArg (eval r) (Lagrange.eq_interpolate hinj hdeg)
  rw [Lagrange.eval_interpolate_not_at_node _ hrw, hnod] at heval
  rw [heval, Finset.mul_sum, Finset.mul_sum]
  apply v.map_sum_lt' hB
  intro i hi
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi, hnod]
  simp only [id_eq]
  have h1 : v (p.eval r) * (v (r - i))⁻¹ ≤ B := by
    rw [v.map_sub_swap]
    exact mul_inv_le_of_le_mul₀ zero_le zero_le (h _ (hw _ hi))
  have h2 : v (s * P.eval i) * (v (p.derivative.eval i))⁻¹ < 1 := by
    apply mul_inv_lt_of_lt_mul₀
    rw [one_mul]
    exact hadj i (hw _ hi)
  calc
    _ = (v (p.eval r) * (v (r - i))⁻¹) *
        (v (s * P.eval i) * (v (p.derivative.eval i))⁻¹) := by
      simp only [v.map_mul, map_inv₀]
      ac_rfl
    _ ≤ B * (v (s * P.eval i) * (v (p.derivative.eval i))⁻¹) := mul_le_mul_left h1 _
    _ < B := by simpa using mul_lt_mul_of_pos_left h2 hB

include hnat in
/-- Transfer from one split monic pencil member to a translate by a constant.
The target must have no critical value smaller than the parameter change. -/
theorem StrictAdjoint.transfer {s c : K} {P p q : K[X]}
    (hadj : StrictAdjoint v s P p)
    (hp : p.Splits) (hm : p.Monic) (hs : p.Separable)
    (hd : P.degree < p.degree)
    (heq : q = p - C c) (hq : q.derivative.Splits)
    (hc : ∀ a, q.derivative.eval a = 0 → v c ≤ v (q.eval a)) :
    StrictAdjoint v s P q := by
  by_cases hc0 : c = 0
  · simpa [heq, hc0] using hadj
  intro r hr
  have hrp : p.eval r = c := sub_eq_zero.mp (by
    simpa only [heq, eval_sub, eval_C] using hr)
  have hb : 0 < v (q.derivative.eval r) := by
    apply v.pos_iff.mpr
    intro hz
    have h := hc r hz
    rw [hr, v.map_zero] at h
    exact (v.pos_iff.mpr hc0).not_ge h
  apply hadj.eval_bound v hp hm hs hd (hrp ▸ hc0) hb
  intro w hw
  have hwc : v (q.eval w) = v c := by rw [heq, eval_sub, eval_C, hw, zero_sub, v.map_neg]
  rw [hrp, ← hwc]
  exact root_separation_of_critical_values v hnat hq hr w (fun a ha => hwc.le.trans (hc a ha))

#print axioms StrictAdjoint.transfer
end MO21003
