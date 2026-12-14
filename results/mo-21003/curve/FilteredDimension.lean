import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Dimension of a quotient by one equation in a filtered algebra -/
namespace MO21003
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

/-- Multiplication by F raises the least filtration degree by exactly one. -/
theorem filtered_dimension {d : ℕ} (U : ℕ → Submodule K B)
    (hm : Monotone U) (hu : ∀ b : B, ∃ n, b ∈ U n)
    (hf : ∀ n, FiniteDimensional K (U n))
    (hd : ∀ n : ℕ, 0 < n → Module.finrank K (U n) = n * d)
    (F : B) (hi : Function.Injective (fun x => F * x))
    (hmul : ∀ n b, F * b ∈ U (n+1) ↔ b ∈ U n) :
    Module.finrank K (B ⧸ Ideal.span {F}) = d := by
  let I := Ideal.span {F}
  let q := (Ideal.Quotient.mkₐ K I).toLinearMap
  let T (n : ℕ) := (U n).map q
  have hT : Monotone T := fun _ _ h => Submodule.map_mono (hm h)
  have hdim (n : ℕ) (hn : 0 < n) : Module.finrank K (T (n+1)) = d := by
    let g := q.comp (U (n+1)).subtype
    let f : U n →ₗ[K] U (n+1) :=
      ((LinearMap.mul K B F).comp (U n).subtype).codRestrict _ fun b =>
        (hmul n b).mpr b.property
    have hfi : Function.Injective f := by
      intro b c h
      exact Subtype.ext (hi (congrArg Subtype.val h))
    have hker : LinearMap.ker g = LinearMap.range f := by
      ext b
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {F}) b.val = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨⟨x,(hmul n x).mp (hx ▸ b.property)⟩,Subtype.ext hx.symm⟩
      · rintro ⟨x,rfl⟩
        exact ⟨x,rfl⟩
    have eql : LinearMap.range g = T (n+1) := by
      simp only [T,g,LinearMap.range_comp,Submodule.range_subtype]
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [hker,eql,LinearMap.finrank_range_of_inj hfi,hd n hn,hd _ (by omega),
      Nat.succ_mul] at h
    omega
  have ht : T 2 = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    obtain ⟨n,hb⟩ := hu b
    have heq : T 2 = T (n+1+1) :=
      Submodule.eq_of_le_of_finrank_eq (hT (by omega))
        ((hdim 1 one_pos).trans (hdim (n+1) (by omega)).symm)
    rw [heq]
    exact ⟨b,hm (by omega : n ≤ n+1+1) hb,rfl⟩
  have h := hdim 1 one_pos
  rw [show 1+1 = (2 : ℕ) from rfl, ht,finrank_top] at h
  exact h

end MO21003
#print axioms MO21003.filtered_dimension
