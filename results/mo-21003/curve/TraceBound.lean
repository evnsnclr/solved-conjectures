import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.Tactic.Ring

/-!
# Positivity from a trace pairing

The argument uses one natural-number translation avoiding cancellation at all
conjugates. For the resulting integral fraction we eliminate unit conjugates
by a recurrence on the positive power sums, including all multiplicities.
-/

namespace MO21003
noncomputable section
open Polynomial

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ)

/-- A weighted sum of units is small in degree zero if it is small in every
strictly positive degree. The recurrence needs no distinctness assumption. -/
private theorem small_moment_zero {ι : Type*} (s : Finset ι) (b w : ι → L)
    (hb : ∀ i ∈ s, v (b i) = 1)
    (hw : ∀ n : ℕ, v (∑ i ∈ s, w i * b i ^ (n + 1)) < 1) :
    v (∑ i ∈ s, w i) < 1 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert i s hi ih =>
    have hbi := hb i (Finset.mem_insert_self i s)
    let w' (j : ι) := (b i - b j) * w j
    have he (n : ℕ) : ∑ j ∈ s, w' j * b j ^ n =
        b i * (∑ j ∈ insert i s, w j * b j ^ n) -
          ∑ j ∈ insert i s, w j * b j ^ (n+1) := by
      have hz : ∑ j ∈ insert i s, w' j * b j ^ n = ∑ j ∈ s, w' j * b j ^ n := by
        rw [Finset.sum_insert hi]
        simp [w']
      rw [← hz, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp [w']; ring
    have hw' (n : ℕ) : v (∑ j ∈ s, w' j * b j ^ (n + 1)) < 1 := by
      rw [he]
      apply lt_of_le_of_lt (v.map_sub _ _) (max_lt _ (hw (n+1)))
      rw [map_mul, hbi, one_mul]
      exact hw n
    have h0 := ih w' (fun j hj => hb j (Finset.mem_insert_of_mem hj)) hw'
    have he0 := he 0
    simp only [pow_zero, mul_one] at he0
    rw [he0] at h0
    have h := (v.map_add _ _).trans_lt (max_lt h0 (hw 0))
    rwa [sub_add_cancel, map_mul, hbi, one_mul] at h

/-- In residue characteristic zero, integral elements with small positive
power sums are all strictly small. -/
theorem small_of_small_moments {ι : Type*} [Fintype ι]
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1) (b : ι → L)
    (hb : ∀ i, v (b i) ≤ 1)
    (hm : ∀ n : ℕ, v (∑ i, b i ^ (n+1)) < 1) (i : ι) :
    v (b i) < 1 := by
  classical
  let s := Finset.univ.filter fun j => v (b j) = 1
  have hs (j : ι) : j ∈ s ↔ v (b j) = 1 := by simp [s]
  have hw (n : ℕ) : v (∑ j ∈ s, (1 : L) * b j ^ (n+1)) < 1 := by
    have hsmall : v (∑ j ∈ Finset.univ \ s, b j ^ (n+1)) < 1 := by
      apply v.map_sum_lt one_ne_zero
      intro j hj
      rw [map_pow]
      exact pow_lt_one₀ zero_le (lt_of_le_of_ne (hb j)
        ((hs j).not.mp (Finset.mem_sdiff.mp hj).2)) n.succ_ne_zero
    have h := (v.map_sub _ _).trans_lt (max_lt (hm n) hsmall)
    rw [← Finset.sum_sdiff (Finset.subset_univ s), add_sub_cancel_left] at h
    simpa only [one_mul] using h
  have h0 := small_moment_zero v s b (fun _ => 1) (fun j hj => (hs j).mp hj) hw
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
  apply lt_of_le_of_ne (hb i)
  intro hi
  exact h0.ne (hnat s.card (Finset.card_pos.mpr ⟨i, (hs i).mpr hi⟩).ne')

/-- At most one natural shift per embedding has positive additive valuation. -/
private theorem exists_unit_shift {ι : Type*} [Finite ι]
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1) (a : ι → L) :
    ∃ n : ℕ, ∀ i, 1 ≤ v (a i + n) := by
  let bad (i : ι) := {n : ℕ | v (a i + n) < 1}
  have hb (i : ι) : (bad i).Subsingleton := by
    have hle (n m : ℕ) (hn : n ∈ bad i) (hm : m ∈ bad i) : n ≤ m := by
      by_contra! h
      have h' := (v.map_sub (a i + n) (a i + m)).trans_lt (max_lt hn hm)
      rw [add_sub_add_left_eq_sub, ← Nat.cast_sub h.le, hnat _ (Nat.sub_ne_zero_of_lt h)] at h'
      exact (lt_irrefl _) h'
    exact fun n hn m hm => le_antisymm (hle n m hn hm) (hle m n hm hn)
  obtain ⟨n, hn⟩ := (Set.finite_iUnion (fun i => (hb i).finite)).exists_notMem
  exact ⟨n, fun i => le_of_not_gt fun h => hn (Set.mem_iUnion.mpr ⟨i, h⟩)⟩

private theorem coeff_prod_roots_le_one (s : Multiset L)
    (hs : ∀ x ∈ s, v x ≤ 1) (n : ℕ) :
    v ((s.map fun a => X - C a).prod.coeff n) ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split <;> simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul]
    apply v.map_sum_le
    intro j _
    rw [map_mul, coeff_sub]
    refine (mul_le_of_le_one_left zero_le ((v.map_sub _ _).trans (max_le ?_ ?_))).trans
      (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy)) j.2)
    · rw [coeff_X]
      split <;> simp
    · rw [coeff_C]
      split
      · exact hs x (Multiset.mem_cons_self x s)
      · simp

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra F L]
    [FiniteDimensional F K] [IsAlgClosed L]

/-- A bound at all conjugates puts the coefficients of the minimal polynomial
in the original valuation ring. -/
theorem isIntegral_of_all_conjugates_le_one (O : ValuationSubring F)
    (hv : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ x ∈ O)
    (z : K) (hz : ∀ σ : K →ₐ[F] L, v (σ z) ≤ 1) : IsIntegral O z := by
  have hi : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hm := minpoly.monic hi
  have hr (x : L) (hx : x ∈ (minpoly F z).aroots L) : v x ≤ 1 := by
    obtain ⟨σ, rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun s : K => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
      (mem_aroots.mp hx).2
    exact hz σ
  have hc : (↑(minpoly F z).coeffs : Set F) ⊆ O.toSubring := by
    intro c h
    obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp h
    apply (hv _).mp
    rw [← coeff_map, (IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
    exact coeff_prod_roots_le_one v _ hr n
  let p := (minpoly F z).toSubring O.toSubring hc
  refine ⟨p, (monic_toSubring _ _ _).mpr hm, ?_⟩
  change aeval z p = 0
  have hmap : p.map (algebraMap O.toSubring F) = minpoly F z := map_toSubring _ _ _
  rw [← aeval_map_algebraMap F z p, hmap, minpoly.aeval]

omit [IsAlgClosed L] in
/-- Restriction of the valuation ring also identifies the strict inequalities. -/
private theorem small_of_restrict (O : ValuationSubring F)
    (hv : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ x ∈ O) {x : F}
    (h : O.valuation x < 1) : v (algebraMap F L x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra! hle
  apply h.not_ge
  rw [O.valuation.one_le_val_iff hx, O.valuation_le_one_iff, ← hv, map_inv₀, map_inv₀]
  exact inv_le_one_of_one_le₀ hle

/-- If the trace pairing against the whole integral closure takes values
in the maximal ideal, every conjugate is in the valuation ideal. This
works for general ordered value groups in residue characteristic zero. -/
theorem small_conjugates_of_trace [CharZero F] (O : ValuationSubring F)
    (hv : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ x ∈ O)
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1)
    (α : K) (htr : ∀ z : K, IsIntegral O z → O.valuation (Algebra.trace F K (α * z)) < 1)
    (σ : K →ₐ[F] L) : v (σ α) < 1 := by
  classical
  obtain ⟨c, hc⟩ := exists_unit_shift v hnat (fun τ : K →ₐ[F] L => τ α)
  have hcv : v (c : L) ≤ 1 := by
    by_cases h : c = 0
    · simp [h]
    · exact (hnat c h).le
  let z := (α + (c : K))⁻¹
  let b := α * z
  have hz (τ : K →ₐ[F] L) : v (τ z) ≤ 1 := by
    dsimp only [z]
    rw [map_inv₀, map_add, map_natCast, map_inv₀]
    exact inv_le_one_of_one_le₀ (hc τ)
  have he (τ : K →ₐ[F] L) : v (τ b) = v (τ α) / v (τ α + c) := by
    dsimp only [b, z]
    rw [map_mul, map_inv₀, map_add, map_natCast, map_mul, map_inv₀, div_eq_mul_inv]
  have hb (τ : K →ₐ[F] L) : v (τ b) ≤ 1 := by
    rw [he, div_le_one₀ (zero_lt_one.trans_le (hc τ))]
    simpa only [add_sub_cancel_right] using (v.map_sub (τ α + c) (c : L)).trans
      (max_le le_rfl (hcv.trans (hc τ)))
  have hzi := isIntegral_of_all_conjugates_le_one v O hv z hz
  have hbi := isIntegral_of_all_conjugates_le_one v O hv b hb
  have hm (n : ℕ) : v (∑ τ : K →ₐ[F] L, τ b ^ (n+1)) < 1 := by
    have h := small_of_restrict v O hv (htr (z * b^n) (hzi.mul (hbi.pow n)))
    rw [← mul_assoc, show α*z = b from rfl, ← pow_succ', trace_eq_sum_embeddings L] at h
    simpa only [map_pow] using h
  have h := small_of_small_moments v hnat (fun τ : K →ₐ[F] L => τ b) hb hm σ
  rw [he, div_lt_one₀ (zero_lt_one.trans_le (hc σ))] at h
  by_contra! hα
  exact h.not_ge ((v.map_add _ _).trans (max_le le_rfl (hcv.trans hα)))

#print axioms MO21003.small_conjugates_of_trace

end
end MO21003
