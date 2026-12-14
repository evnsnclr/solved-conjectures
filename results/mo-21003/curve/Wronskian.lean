import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Choose

/-!
# Wronskians over a differential field

Suppose the constants of a derivation of K over k are exactly k. For
independent elements zᵢ, any nonzero solution of all but the last Wronskian
row has independent coefficients over k, and the last row is nonzero.
Induct on the number of columns, normalizing one coefficient to 1 and
differentiating. The same normalization preserves every k-linear relation
among the coefficients, so one induction proves both conclusions.
-/

namespace MO21003

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
  (D : Derivation k K K) (hc : ∀ x : K, D x = 0 → ∃ c : k, x = algebraMap k K c)
  {z : ι → K} (hz : LinearIndependent k z)

include hc hz

private theorem wronskian_rows {n : ℕ} (s : Finset ι) (hs : s.card = n + 1)
    (a : ι → K) (ha : ∃ i ∈ s, a i ≠ 0)
    (hrow : ∀ j : ℕ, j < n → ∑ i ∈ s, a i * D^[j] (z i) = 0) :
    (∑ i ∈ s, a i * D^[n] (z i)) ≠ 0 ∧
      ∀ r : ι → k, ∑ i ∈ s, r i • a i = 0 → ∀ i ∈ s, r i = 0 := by
  classical
  induction n generalizing s a with
  | zero =>
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    obtain ⟨j,hj,ha⟩ := ha
    obtain rfl := Finset.mem_singleton.mp hj
    simp only [Finset.sum_singleton, Function.iterate_zero_apply, Finset.mem_singleton]
    refine ⟨mul_ne_zero ha (hz.ne_zero _), ?_⟩
    intro r h l hl
    subst l
    exact (smul_eq_zero.mp h).resolve_right ha
  | succ n ih =>
    obtain ⟨p,hp,hap⟩ := ha
    let b : ι → K := fun i => (a p)⁻¹ * a i
    have bp : b p = 1 := inv_mul_cancel₀ hap
    have dbp : D (b p) = 0 := by rw [bp, D.map_one_eq_zero]
    have berase (f : ι → K) (hf : f p = 0) :
        ∑ i ∈ s.erase p, f i = ∑ i ∈ s, f i := by
      rw [← Finset.sum_erase_add s f hp, hf, add_zero]
    have bscale (j : ℕ) :
        ∑ i ∈ s, b i * D^[j] (z i) = (a p)⁻¹ * ∑ i ∈ s, a i * D^[j] (z i) := by
      simp only [b, mul_assoc, Finset.mul_sum]
    have brow (j : ℕ) (hj : j < n + 1) : ∑ i ∈ s, b i * D^[j] (z i) = 0 := by
      rw [bscale, hrow j hj, mul_zero]
    -- If every normalized entry is constant, row zero contradicts independence.
    have hn : ∃ i ∈ s.erase p, D (b i) ≠ 0 := by
      by_contra! h
      have hrep (i : ι) : ∃ c : k, i ∈ s → b i = algebraMap k K c := by
        by_cases hi : i ∈ s
        · have hzero : D (b i) = 0 := by
            by_cases hip : i = p
            · rw [hip, dbp]
            exact h i (Finset.mem_erase.mpr ⟨hip,hi⟩)
          obtain ⟨c,he⟩ := hc _ hzero
          exact ⟨c,fun _ => he⟩
        exact ⟨0,fun h => (hi h).elim⟩
      choose c he using hrep
      have hlin : ∑ i ∈ s, c i • z i = 0 := by
        rw [← brow 0 (Nat.succ_pos n)]
        exact Finset.sum_congr rfl fun i hi => by rw [he i hi, Algebra.smul_def]; rfl
      have heq := he p hp
      rw [bp, linearIndependent_iff'.mp hz s c hlin p hp, map_zero] at heq
      exact one_ne_zero heq
    -- The derivative of row j relates the shorter system to row j + 1.
    have step (j : ℕ) (hj : j < n + 1) :
        (∑ i ∈ s.erase p, D (b i) * D^[j] (z i)) +
          (∑ i ∈ s, b i * D^[j+1] (z i)) = 0 := by
      rw [berase _ (by rw [dbp,zero_mul]), ← Finset.sum_add_distrib]
      have hd := congrArg D (brow j hj)
      rw [map_sum, map_zero] at hd
      rw [← hd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.leibniz (b i) (D^[j] (z i)), smul_eq_mul, smul_eq_mul,
        Function.iterate_succ_apply', add_comm, mul_comm (D (b i))]
    have her : (s.erase p).card = n + 1 := by rw [Finset.card_erase_of_mem hp, hs]; rfl
    have hdr (j : ℕ) (hj : j < n) : ∑ i ∈ s.erase p, D (b i) * D^[j] (z i) = 0 := by
      have h := step j (Nat.lt_succ_of_lt hj)
      rwa [brow (j+1) (Nat.succ_lt_succ hj), add_zero] at h
    obtain ⟨hlast,hind⟩ := ih (s.erase p) her (fun i => D (b i)) hn hdr
    constructor
    · intro h
      have hs' := step n (Nat.lt_succ_self _)
      rw [bscale, h, mul_zero, add_zero] at hs'
      exact hlast hs'
    · intro r hr i hi
      have hb : ∑ j ∈ s, r j • b j = 0 := by
        simp only [b, ← mul_smul_comm, ← Finset.mul_sum, hr, mul_zero]
      have dr : ∑ j ∈ s.erase p, r j • D (b j) = 0 := by
        rw [berase _ (by rw [dbp,smul_zero])]
        simpa only [map_sum, D.map_smul, map_zero] using congrArg D hb
      by_cases hip : i = p
      · subst i
        have h0 : ∑ j ∈ s.erase p, r j • a j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hind r dr j hj, zero_smul]
        rw [← Finset.sum_erase_add s _ hp, h0, zero_add] at hr
        exact (smul_eq_zero.mp hr).resolve_right hap
      exact hind r dr i (Finset.mem_erase.mpr ⟨hip,hi⟩)

variable [Fintype ι]

/-- The Wronskian of elements independent over the constants is nonsingular. -/
theorem wronskian_bijective :
    Function.Bijective (fun a : ι → K => fun j : Fin (Fintype.card ι) =>
      ∑ i, a i * D^[j.val] (z i)) := by
  let W : (ι → K) →ₗ[K] (Fin (Fintype.card ι) → K) :=
    { toFun := fun a j => ∑ i, a i * D^[j.val] (z i)
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        funext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    let n := Fintype.card ι - 1
    have he : Fintype.card ι = n + 1 := (Nat.sub_add_cancel hpos).symm
    have hlt : n < Fintype.card ι := he.symm ▸ Nat.lt_succ_self n
    have hr (j : ℕ) (hj : j < Fintype.card ι) : ∑ i, a i * D^[j] (z i) = 0 :=
      congrFun ha ⟨j,hj⟩
    have hs : (Finset.univ : Finset ι).card = n + 1 := he
    exact (wronskian_rows D hc hz _ hs a ⟨i,Finset.mem_univ _,hi⟩
      (fun j hj => hr j (hj.trans hlt))).1 (hr n hlt)
  have hdim : Module.finrank K (ι → K) = Module.finrank K (Fin (Fintype.card ι) → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Prescribe a nonzero last row and zeros in the earlier rows. The resulting
coefficients are independent over the field of constants. -/
theorem wronskian_solution {n : ℕ} (hd : Fintype.card ι = n + 1) (r : K) (hr : r ≠ 0) :
    ∃ a : ι → K, LinearIndependent k a ∧
      (∀ j : ℕ, j < n → ∑ i, a i * D^[j] (z i) = 0) ∧
      ∑ i, a i * D^[n] (z i) = r := by
  obtain ⟨a,ha⟩ := (wronskian_bijective D hc hz).2
    (fun j => if j.val = n then r else 0)
  have hlt : n < Fintype.card ι := hd.symm ▸ Nat.lt_succ_self n
  have hlast : ∑ i, a i * D^[n] (z i) = r := by
    simpa only [ite_true] using congrFun ha ⟨n,hlt⟩
  have hrow (j : ℕ) (hj : j < n) : ∑ i, a i * D^[j] (z i) = 0 := by
    simpa only [ite_eq_right hj.ne] using congrFun ha ⟨j,hj.trans hlt⟩
  have hne : ∃ i ∈ (Finset.univ : Finset ι), a i ≠ 0 := by
    by_contra! h
    exact hr (hlast.symm.trans (Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul]))
  have hs : (Finset.univ : Finset ι).card = n + 1 := hd
  have hind := (wronskian_rows D hc hz _ hs a hne hrow).2
  exact ⟨a, Fintype.linearIndependent_iff.mpr fun c h i => hind c h i (Finset.mem_univ _),
    hrow, hlast⟩

end MO21003

#print axioms MO21003.wronskian_bijective
#print axioms MO21003.wronskian_solution
