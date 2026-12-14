import PencilTransfer

/-! # Recover the finite natural indexing used by the pole criterion -/
open Polynomial

namespace MO21003
variable {K Γ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

theorem StrictAdjoint.nodes {x : K} {P p : K[X]}
    (h : StrictAdjoint v x P p) (hm : p.Monic) :
    ∃ (I : Finset ℕ) (r : ℕ → K),
      p = Lagrange.nodal I r ∧ Set.InjOn r I ∧
      ∀ i ∈ I, v (x * (P.eval (r i) / p.derivative.eval (r i))) < 1 := by
  classical
  let S : Finset K := ⟨p.roots, nodup_roots (h.separable v)⟩
  let a : S → ℕ := fun i => (Fintype.equivFin S i).val
  have ha : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin S).injective
  let r : ℕ → K := Function.extend a (fun i => (i : K)) (fun _ => 0)
  have hr (i : S) : r (a i) = (i : K) := ha.extend_apply _ _ _
  let I := Finset.univ.image a
  have hnod : p = Lagrange.nodal I r := by
    rw [Lagrange.nodal, Finset.prod_image ha.injOn]
    simp only [hr]
    rw [Finset.prod_coe_sort S (fun j => X - C j)]
    exact (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  refine ⟨I, r, hnod, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    rw [hr, hr] at hij
    exact congrArg a (Subtype.ext hij)
  intro i hi
  have hz : p.eval (r i) = 0 := by rw [hnod]; exact Lagrange.eval_nodal_at_node hi
  have ht := h _ hz
  rw [← mul_div_assoc, map_div₀, div_lt_one₀ (zero_le.trans_lt ht)]
  exact ht

theorem StrictAdjoint.nodes_aeval {A : Type*} [CommRing A] [Algebra A K]
    {x : K} {P p : A[X]}
    (h : StrictAdjoint v x (P.map (algebraMap A K)) (p.map (algebraMap A K)))
    (hm : (p.map (algebraMap A K)).Monic) :
    ∃ (I : Finset ℕ) (r : ℕ → K),
      p.map (algebraMap A K) = Lagrange.nodal I r ∧ Set.InjOn r I ∧
      ∀ i ∈ I, v (x * (aeval (r i) P / aeval (r i) p.derivative)) < 1 := by
  simpa only [derivative_map, eval_map_algebraMap] using h.nodes v hm

#print axioms StrictAdjoint.nodes_aeval
end MO21003
