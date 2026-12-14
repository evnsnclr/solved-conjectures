import AxImplicit
import Mathlib.Algebra.Polynomial.Taylor

/-! Algebraic adjunction needs no convergence. If the roots of the
derivative belong to the base, the full value group and residue supply a
single base center closer to the target than any of them, and closer than
zero. Translate the polynomial to this center and apply implicit estimates. -/

namespace TarskiAx
open Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

omit [CharZero C] in
lemma choose_center (H : Scale C v) (hf : Full v A) (hx : x ∉ A)
    (p : A[X]) (hp : p ≠ 0) (hbase : ∀ z : K, aeval z p = 0 → z ∈ A) :
    ∃ a : A, v (x-a) < v x ∧ ∀ z : K, aeval z p = 0 → v (x-a) < v (z-a) := by
  classical
  let q := p.map (algebraMap A K)
  let s := insert 0 q.roots.toFinset
  have h0 : (0 : K) ∈ s := Finset.mem_insert_self ..
  have hm (z : K) : aeval z p = 0 ↔ z ∈ q.roots.toFinset := by
    have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap A K).injective).mpr hp
    rw [Multiset.mem_toFinset, mem_roots hq, IsRoot, ← eval_map_algebraMap]
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image s (fun z => v (x-z)) ⟨0,h0⟩
  have hba : b ∈ A := by
    rcases Finset.mem_insert.mp hb with e|e
    · rw [e]; exact A.zero_mem
    exact hbase _ ((hm _).mpr e)
  obtain ⟨a,ha⟩ := hf.improve H hx (⟨b,hba⟩ : A)
  have h (z) (hz : z ∈ s) : v (x - a) < v (x - z) := ha.trans_le (hmin z hz)
  refine ⟨a, by simpa using h 0 h0, ?_⟩
  intro z hz
  have he := h z (Finset.mem_insert_of_mem ((hm z).mp hz))
  have hq := v.map_sub_eq_of_lt_right he
  rw [sub_sub_sub_cancel_left] at hq
  exact he.trans_eq hq.symm

theorem gets_of_critical_points [IsAlgClosed K] (H : Scale C v) (hf : Full v A)
    (hx : x ∉ A)
    (p : A[X]) (hp : aeval x p = 0) (hne : aeval x p.derivative ≠ 0)
    (hbase : ∀ z : K, aeval z p.derivative = 0 → z ∈ A) :
    Gets C χ (A : Set K) x := by
  have he : p.derivative ≠ 0 := fun h => hne (by rw [h, map_zero])
  obtain ⟨a,ha,hh⟩ := choose_center H hf hx p.derivative he hbase
  let q := (taylor a p).map (algebraMap A K)
  have hc (i : ℕ) : q.coeff i ∈ A := by
    rw [show q = _ from rfl, coeff_map]
    exact ((taylor a p).coeff i).property
  have hq : q.eval (x-a) = 0 := by
    dsimp only [q]
    rw [eval_map_algebraMap, taylor_apply, aeval_comp, map_add, aeval_X, aeval_C]
    change aeval (x - (a : K) + a) p = 0
    rw [sub_add_cancel, hp]
  have hd (b : K) : q.derivative.eval b = aeval (b + (a : K)) p.derivative := by
    dsimp only [q]
    rw [derivative_map, eval_map_algebraMap, taylor_apply, derivative_comp,
      map_add, derivative_X, derivative_C, add_zero, one_mul, aeval_comp, map_add,
      aeval_X, aeval_C]
    rfl
  apply gets_of_approximation a.property ha
  apply request_bound H hc hq
  · rw [hd, sub_add_cancel]; exact hne
  · intro b hb
    rw [hd] at hb
    have h := hh _ hb
    rw [add_sub_cancel_right] at h
    exact h

end TarskiAx
