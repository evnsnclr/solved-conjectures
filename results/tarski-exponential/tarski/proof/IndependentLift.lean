import LiftJacobian
import Frozen

/-!
# Preservation of polynomial relations in a regular lift

Algebraic part of Berarducci–Gallinaro (arXiv:2603.08365v3), Lemma 13.3 and
Theorem 14.2 over the rationals for independent exponential arguments.
Given a lift solving the original equations, no polynomial vanishing in the
residue can survive upstairs. A strict drop in transcendence degree would
contradict the upper bound in LiftJacobian and real Schanuel in the residue.
This avoids choosing replacement equations via Lemma 13.2.

Existence and uniqueness of a lift for a fixed system, and the treatment
of dependent arguments, are separate questions.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem
variable {n l : ℕ}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_eq {E : Type} [Field E] [Algebra ℚ E] (s : Set E) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ s) = Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let : FaithfulSMul ℚ ↥(Algebra.adjoin ℚ s) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (RingHom.injective _)
  have h := trdeg_add_eq (A := ↥(IntermediateField.adjoin ℚ s)) ℚ ↥(Algebra.adjoin ℚ s)
  rwa [trdeg_eq_zero (R := ↥(Algebra.adjoin ℚ s)) (A := ↥(IntermediateField.adjoin ℚ s)),
    add_zero] at h

/-- In the residue, real Schanuel provides the opposite transcendence-degree inequality. -/
theorem trdeg_ge_of_schanuel (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (z : Coordinates n l → ℝ)
    (hexp : ∀ i, z (.inr i) = Real.exp (z (.inl (g i))))
    (hli : LinearIndependent ℚ (fun i ↦ z (.inl (g i)))) :
    (l : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) := by
  let x : Fin l → ℝ := fun i ↦ z (.inl (g i))
  have hsub : Set.range x ∪ Set.range (Real.exp ∘ x) ⊆ Set.range z := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl (g i), rfl⟩
    · exact ⟨.inr i, hexp i⟩
  have h := IntermediateField.adjoin.mono ℚ _ _ hsub
  rw [trdeg_adjoin_eq]
  exact (sc l x hli).trans (trdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion_injective h))

section Specialization
variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]

omit [IsDomain A] in
theorem trdeg_le_of_regular_embedding {E : Type} [Field E] [CharZero E]
    (f : A →ₐ[ℚ] E) (hf : Function.Injective f) (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) ≤ l := by
  have hw (k : Fin n) : aeval (f ∘ z) (P k) = 0 :=
    (comp_aeval_apply z f (P k)).symm.trans ((congrArg f (hz k)).trans (map_zero f))
  have hr : (expJac g P (f ∘ z)).det ≠ 0 := by
    intro h
    exact hreg (hf ((map_expJac_det f g P z).trans (h.trans (map_zero f).symm)))
  let F := Algebra.adjoin ℚ (Set.range z)
  have hk : Function.Injective (f.comp F.val) := hf.comp Subtype.val_injective
  have inj : Function.Injective (f.comp F.val).rangeRestrict := by
    intro a b h
    exact hk (congrArg Subtype.val h)
  apply (trdeg_le_of_injective _ inj).trans
  rw [AlgHom.range_comp, Subalgebra.range_val, show F = Algebra.adjoin ℚ (Set.range z) from rfl,
    ← Algebra.adjoin_image, ← Set.range_comp, trdeg_adjoin_eq]
  exact trdeg_le_of_regular g P (f ∘ z) hw hr

theorem trdeg_le_of_regular_domain (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) ≤ l := by
  let : FaithfulSMul ℚ A :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (RingHom.injective _)
  let : CharZero A := Algebra.charZero_of_charZero ℚ A
  let : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (IsFractionRing.injective A _)
  let : CharZero (FractionRing A) := Algebra.charZero_of_charZero A _
  let : Algebra ℚ (FractionRing A) := DivisionRing.toRatAlgebra
  exact trdeg_le_of_regular_embedding (algebraMap A (FractionRing A)).toRatAlgHom
    (IsFractionRing.injective A _) g P z hz hreg

/-- The residue is injective on the polynomial algebra of the lift. -/
theorem injective_regular_lift (sc : RealSchanuelConjecture)
    (ρ : A →ₐ[ℚ] ℝ) (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (ρ ∘ z)).det ≠ 0)
    (hexp : ∀ i, ρ (z (.inr i)) = Real.exp (ρ (z (.inl (g i)))))
    (hli : LinearIndependent ℚ (fun i ↦ ρ (z (.inl (g i))))) :
    Function.Injective (ρ.comp (Algebra.adjoin ℚ (Set.range z)).val) := by
  let S := Algebra.adjoin ℚ (Set.range z)
  let f := ρ.comp S.val
  have hr : (expJac g P z).det ≠ 0 := by
    intro h
    exact hreg ((map_expJac_det ρ g P z).symm.trans ((congrArg ρ h).trans (map_zero ρ)))
  have hupper : Algebra.trdeg ℚ S ≤ l := trdeg_le_of_regular_domain g P z hz hr
  have hlower : (l : Cardinal) ≤ Algebra.trdeg ℚ f.range := by
    unfold f S
    rw [AlgHom.range_comp, Subalgebra.range_val, ← Algebra.adjoin_image, ← Set.range_comp]
    exact trdeg_ge_of_schanuel sc g (ρ ∘ z) hexp hli
  by_contra h
  have hni : ¬ Function.Injective f.rangeRestrict := by
    intro hin
    exact h (fun _ _ heq ↦ hin (Subtype.ext heq))
  exact (not_lt_of_ge (hupper.trans hlower))
    (Support.TranscendenceDrop.trdeg_lt_of_surjective_not_injective
      f.rangeRestrict f.rangeRestrict_surjective hni
        (hupper.trans_lt Cardinal.natCast_lt_aleph0))

/-- Every rational polynomial vanishes at the lift iff it vanishes in the residue. -/
theorem regular_lift_relations (sc : RealSchanuelConjecture)
    (ρ : A →ₐ[ℚ] ℝ) (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (ρ ∘ z)).det ≠ 0)
    (hexp : ∀ i, ρ (z (.inr i)) = Real.exp (ρ (z (.inl (g i)))))
    (hli : LinearIndependent ℚ (fun i ↦ ρ (z (.inl (g i)))))
    (q : MvPolynomial (Coordinates n l) ℚ) :
    aeval (ρ ∘ z) q = 0 ↔ aeval z q = 0 := by
  change aeval (fun j ↦ ρ (z j)) q = 0 ↔ _
  rw [← comp_aeval_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hq : aeval z q ∈ Algebra.adjoin ℚ (Set.range z) := by
    rw [← aeval_range]
    exact ⟨q, rfl⟩
  have hk := injective_regular_lift sc ρ g P z hz hreg hexp hli
  exact congrArg Subtype.val (hk (a₁ := ⟨aeval z q, hq⟩) (a₂ := 0)
    (h.trans (map_zero ρ).symm))

end Specialization

end TarskiLift
