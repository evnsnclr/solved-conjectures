import StandardLift
import DependentRank
import LinearConstraints

/-!
# Standard-part lifts without an independence restriction

This is the algebraic lifting step in Berarducci–Gallinaro, arXiv:2603.08365v3,
Theorem 14.2. The only lifting assumption is the fixed-system statement for
regular solutions from Lemma 13.1. Instead of eliminating dependent arguments,
we first arrange that the chosen system enforces a bound on the rational rank.
The graph predicate must respect integer relations on the arguments.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem ArchimedeanClass
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

theorem schanuel_subfamily (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (z : Coordinates n l → ℝ)
    (hexp : ∀ i, z (.inr i) = Real.exp (z (.inl (g i))))
    {κ : Type} [Fintype κ] (b : κ → Fin l)
    (hli : LinearIndependent ℚ (fun j ↦ z (.inl (g (b j))))) :
    (Fintype.card κ : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) := by
  let e := (Fintype.equivFin κ).symm
  let x : Fin (Fintype.card κ) → ℝ := fun i ↦ z (.inl (g (b (e i))))
  have hsub : Set.range x ∪ Set.range (Real.exp ∘ x) ⊆ Set.range z := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl (g (b (e i))), rfl⟩
    · exact ⟨.inr (b (e i)), hexp _⟩
  have h := IntermediateField.adjoin.mono ℚ _ _ hsub
  rw [trdeg_adjoin_eq]
  exact (sc _ x (hli.comp e e.injective)).trans (trdeg_le_of_injective
    (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h))

theorem boundedField_of_same_rank (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → K)
    (hf : ∀ i, 0 ≤ mk (z i)) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (stdPart ∘ z)).det ≠ 0)
    (hexp : ∀ i, stdPart (z (.inr i)) = Real.exp (stdPart (z (.inl (g i)))))
    (he : ExpRelations g z) {κ : Type} [Fintype κ] (b : κ → Fin l)
    (hli : LinearIndependent ℚ (fun j ↦ stdPart (z (.inl (g (b j))))))
    (hspan : ∀ i, z (.inl (g i)) ∈ Submodule.span ℚ
      (Set.range fun j ↦ z (.inl (g (b j))))) :
    BoundedField z := by
  let w : Coordinates n l → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
  let S := Algebra.adjoin ℚ (Set.range w)
  let f := (residue K).comp S.val
  have hupper : Algebra.trdeg ℚ S ≤ Fintype.card κ := by
    have hrw : (expJac g P w).det ≠ 0 := by
      intro h
      exact hreg ((map_expJac_det (residue K) g P w).symm.trans
        ((congrArg (residue K) h).trans (map_zero _)))
    let j := (boundedAlgebra K).val
    have hr : (expJac g P z).det ≠ 0 := by
      intro h
      exact hrw (Subtype.ext ((map_expJac_det j g P w).trans h))
    have hinj : Function.Injective (j.comp S.val).rangeRestrict := by
      intro a b h
      have hk : Function.Injective (j.comp S.val) :=
        (show Function.Injective j from Subtype.val_injective).comp Subtype.val_injective
      have hv := congrArg (fun x : (j.comp S.val).range ↦ x.val) h
      exact hk hv
    apply (trdeg_le_of_injective _ hinj).trans
    rw [AlgHom.range_comp, Subalgebra.range_val, show S = Algebra.adjoin ℚ (Set.range w) from rfl,
      ← Algebra.adjoin_image, ← Set.range_comp, trdeg_adjoin_eq]
    exact trdeg_le_of_regular_span g P z hz hr he (fun i ↦ z (.inl (g (b i)))) hspan
  have hlower : (Fintype.card κ : Cardinal) ≤ Algebra.trdeg ℚ f.range := by
    unfold f S
    rw [AlgHom.range_comp, Subalgebra.range_val, ← Algebra.adjoin_image, ← Set.range_comp]
    exact schanuel_subfamily sc g (stdPart ∘ z) hexp b hli
  have hinj : Function.Injective f := by
    by_contra h
    have hni : ¬ Function.Injective f.rangeRestrict :=
      fun hi ↦ h (fun _ _ heq ↦ hi (Subtype.ext heq))
    exact (not_lt_of_ge (hupper.trans hlower))
      (Support.TranscendenceDrop.trdeg_lt_of_surjective_not_injective
        f.rangeRestrict f.rangeRestrict_surjective hni
          (hupper.trans_lt Cardinal.natCast_lt_aleph0))
  rw [boundedField_iff z hf]
  intro q hq
  have hw : aeval w q ∈ S := by
    unfold S
    rw [← aeval_range]
    exact ⟨q,rfl⟩
  have hh : f ⟨aeval w q, hw⟩ = f 0 :=
    (comp_aeval_apply w (residue K) q).trans (hq.trans (map_zero f).symm)
  exact (comp_aeval_apply w (boundedAlgebra K).val q).symm.trans
    (congrArg (fun x : S ↦ (x.val : K)) (hinj hh))

/-- Arbitrary rational linear dependencies are allowed. G records the graph
and domain restrictions. The fixed-system hypothesis is needed for existence
and uniqueness at this real point, for every regular defining system there. -/
theorem existsUnique_lift (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (hg : Function.Injective g)
    (P : Equations n l) (a : Coordinates n l → ℝ) (G : (Coordinates n l → K) → Prop)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    (he : ∀ z, G z → ExpRelations g z)
    (hlift : ∀ Q : Equations n l, (∀ k, aeval a (Q k) = 0) → (expJac g Q a).det ≠ 0 →
      ∃! z, G z ∧ stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧ ∀ k, aeval z (Q k) = 0) :
    ∃! z, G z ∧ stdPart ∘ z = a ∧ BoundedField z := by
  let x (i : Fin l) := a (.inl (g i))
  obtain ⟨κ,b,hb,hsp,hli⟩ := exists_linearIndependent' ℚ x
  let : Finite κ := Finite.of_injective b hb
  let := Fintype.ofFinite κ
  have hspan (i) : x i ∈ Submodule.span ℚ (Set.range (x ∘ b)) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨Q,hQ,hr,hS⟩ := constrain_arguments g hg P a ha hreg b hspan
  obtain ⟨z, ⟨hG, hst, hf, hz⟩, hu⟩ := hlift Q hQ hr
  subst a
  refine ⟨z, ⟨hG, rfl, boundedField_of_same_rank sc g Q z hf hz hr hexp (he z hG) b hli
    (hS K z hz)⟩, ?_⟩
  rintro y ⟨hy, hres, hb⟩
  refine hu y ⟨hy, hres, hb.coord, fun k ↦ ?_⟩
  apply (boundedField_iff y hb.coord).mp hb
  rw [hres, hQ]

end TarskiLift
