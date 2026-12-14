import Transfer

/-!
# Descent of strict adjoints in the parameter

Interpolation at the translates `u + i` over an equicharacteristic zero
valued field preserves strict bounds on evaluations. This gives a direct
coefficient descent without triangular elimination.
-/

open Polynomial
namespace MO21003

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

theorem coeff_bound_nodal {ι : Type*} (S : Finset ι) (a : ι → K)
    (ha : ∀ i ∈ S, v (a i) ≤ 1) :
    ∀ n : ℕ, v ((Lagrange.nodal S a).coeff n) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => rintro (_ | n) <;> simp [coeff_one]
  | @insert i S hi ih =>
    have hai := ha i (Finset.mem_insert_self ..)
    have hb := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Lagrange.nodal_insert_eq_nodal hi]
    rintro (_ | n)
    · rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
        v.map_mul, v.map_neg, ← coeff_zero_eq_eval_zero]
      exact (mul_le_of_le_one_left zero_le hai).trans (hb 0)
    rw [coeff_X_sub_C_mul]
    refine v.map_sub_le (hb n) ?_
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hai).trans (hb _)

theorem coeff_bound_basis {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → K)
    (ha : ∀ i ∈ S, v (a i) ≤ 1)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v (a i - a j) = 1)
    {i : ι} (hi : i ∈ S) (n : ℕ) :
    v ((Lagrange.basis S a i).coeff n) ≤ 1 := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
    coeff_C_mul, v.map_mul]
  have hw : v (Lagrange.nodalWeight S a i) = 1 := by
    rw [Lagrange.nodalWeight, map_prod]
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    rw [map_inv₀, hdist _ hi _ hj (Ne.symm hji), inv_one]
  rw [hw, one_mul]
  exact coeff_bound_nodal v _ _ (fun j hj => ha j (Finset.mem_of_mem_erase hj)) n

/-- Interpolation at integral nodes distinct modulo the maximal ideal preserves strict bounds. -/
theorem coeff_bound_interpolate {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → K)
    (ha : ∀ i ∈ S, v (a i) ≤ 1)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v (a i - a j) = 1)
    {p : K[X]} (hd : p.degree < S.card)
    (s : K) {B : Γ} (hB : 0 < B) (h : ∀ i ∈ S, v (s * p.eval (a i)) < B) (n : ℕ) :
    v (s * p.coeff n) < B := by
  have hinj : Set.InjOn a S := by
    intro i hi j hj he
    by_contra hne
    have hx := hdist i hi j hj hne
    rw [he, sub_self, v.map_zero] at hx
    exact zero_ne_one hx
  rw [Lagrange.eq_interpolate hinj hd, Lagrange.interpolate_apply, finsetSum_coeff, Finset.mul_sum]
  apply v.map_sum_lt' hB
  intro i hi
  rw [coeff_C_mul, ← mul_assoc, v.map_mul]
  exact (mul_le_of_le_one_right zero_le (coeff_bound_basis v S a ha hdist hi n)).trans_lt (h i hi)

variable (hnat : ∀ n : ℕ, 0 < n → v (n : K) = 1)

include hnat in
/-- Strictness at all natural translates of an integral parameter implies
strictness of each coefficient with respect to that parameter. -/
theorem StrictAdjoint.of_translates {s u : K} {p : K[X]} {P : K[X][X]}
    (hu : v u ≤ 1) (h : ∀ i : ℕ, StrictAdjoint v s (P.eval (C (u + i))) p) (n : ℕ) :
    StrictAdjoint v s (P.coeff n) p := by
  intro w hw
  let b := P.map (evalRingHom w)
  have heval (i : ℕ) : b.eval (u + i) = eval w (P.eval (C (u + i))) := by
    simpa [coe_evalRingHom, b] using P.eval_map_apply (evalRingHom w) (C (u + i))
  have hdeg : b.degree < (Finset.range (b.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact b.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  have ha (i : ℕ) : v (u + i) ≤ 1 := by
    apply v.map_add_le hu
    cases i with
    | zero => simp
    | succ n => exact (hnat _ (Nat.succ_pos _)).le
  have hd (i j : ℕ) (hij : i ≠ j) : v ((u + i) - (u + j)) = 1 := by
    rw [add_sub_add_left_eq_sub]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [v.map_sub_swap, ← Nat.cast_sub hlt.le, hnat _ (Nat.sub_pos_of_lt hlt)]
    rw [← Nat.cast_sub hgt.le, hnat _ (Nat.sub_pos_of_lt hgt)]
  have hx : v (s * b.coeff n) < v (p.derivative.eval w) :=
    coeff_bound_interpolate v _ (fun i : ℕ => u + i) (fun i _ => ha i)
      (fun i _ j _ => hd i j) hdeg s (zero_le.trans_lt (h 0 w hw))
      (fun i _ => by rw [heval]; exact h i w hw) n
  simpa [b, coeff_map] using hx


include hnat in
/-- Descent to parameter coefficients for `p = H_u`, `t = s^d`.
Each proposed translate need only satisfy the adjoint bound on its own fibre. -/
theorem StrictAdjoint.transfer_coeff {s u t : K} {p : K[X]} {P : K[X][X]}
    (hu : v u ≤ 1) (hp : p.derivative.Splits)
    (hc : ∀ a, p.derivative.eval a = 0 → v t ≤ v (p.eval a))
    (h : ∀ i : ℕ, let q := p - C (i * t)
                  let A := P.eval (C (u + i))
                  q.Splits ∧ q.Monic ∧ q.Separable ∧ A.degree < q.degree ∧
                    StrictAdjoint v s A q) (n : ℕ) :
    StrictAdjoint v s (P.coeff n) p := by
  apply StrictAdjoint.of_translates v hnat hu _ n
  intro i
  obtain ⟨hs, hm, he, hd, ha⟩ := h i
  refine StrictAdjoint.transfer v hnat (c := -(i * t)) ha hs hm he hd ?_ hp ?_
  · rw [map_neg, sub_neg_eq_add, sub_add_cancel]
  intro a had
  rw [v.map_neg, v.map_mul]
  have hi : v (i : K) ≤ 1 := by
    cases i with
    | zero => simp
    | succ j => exact (hnat _ (Nat.succ_pos _)).le
  exact (mul_le_of_le_one_left zero_le hi).trans (hc a had)

#print axioms StrictAdjoint.transfer_coeff
end MO21003
