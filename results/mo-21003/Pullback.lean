import Projection

/-!
# Lift the specified rational points to a finite base change

Both parametrizations are stated as identities on the two affine charts.
Rational-point liftability of the surface follows by the universal property.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta Filter
namespace MO21003
noncomputable section

/-- Any endomorphism of Spec ℚ is the identity. -/
theorem rational_endomorphism (e : sp ℚ ⟶ sp ℚ) : e = 𝟙 _ := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective e
  have h : φ = 𝟙 _ := CommRingCat.hom_ext (Subsingleton.elim _ _)
  rw [h, Spec.map_id]

theorem model_of_pullback {f : Binary} {g : RatFunc ℚ}
    {S B T : Scheme.{0}} (j : sp Binary ⟶ S) [IsDominant j]
    (u : S ⟶ B) (c : T ⟶ B) [IsFinite c] (v : ℚ → (sp ℚ ⟶ B)) (w : ℚ → (sp ℚ ⟶ T))
    (hu : ∀ p, affinePoint p ≫ j ≫ u = v (atPair f p))
    (hc : ∀ᶠ t in (cofinite : Filter ℚ), w t ≫ c = v (ev t g))
    (π : pullback u c ⟶ sp ℚ) [GeometricallyIntegral π] (hp : Projective π)
    (hd : 0 < topologicalKrullDim (pullback u c : Scheme.{0})) (hgt : GeneralType π ∅) :
    HasModel f g := by
  refine ⟨_, S, π, pullback.fst u c, j, inferInstance, hp, hd, hgt,
    inferInstance, inferInstance, ?_⟩
  filter_upwards [hc] with t ht
  intro p he
  have comm : (affinePoint p ≫ j) ≫ u = w t ≫ c := by
    rw [Category.assoc, hu, he, ht]
  exact ⟨pullback.lift (affinePoint p ≫ j) (w t) comm,
    rational_endomorphism _, pullback.lift_fst _ _ _⟩

end
end MO21003
#print axioms MO21003.model_of_pullback
