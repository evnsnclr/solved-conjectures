import WeakBL
import Descent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Finite projections of exceptional sets

A finite morphism from an integral scheme cannot send a proper closed
subset onto the image of a dense chart. This converts weak Bombieri–Lang
on a projective cover into one polynomial equation in the original plane.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Filter
namespace MO21003
noncomputable section

theorem proper_image {Y S : Scheme.{0}} [IsIntegral Y]
    (ρ : Y ⟶ S) [IsFinite ρ] (Z : Set Y) (hc : IsClosed Z) (hp : Z ≠ Set.univ) :
    IsClosed (ρ '' Z) ∧ ρ '' Z ≠ Set.univ := by
  refine ⟨ρ.isClosedMap Z hc, fun hu => ?_⟩
  have h : ρ (genericPoint Y) ∈ ρ '' Z := hu.symm ▸ Set.mem_univ _
  obtain ⟨z, hz, hρ⟩ := h
  have he : genericPoint Y = z :=
    (ρ.isDiscrete_preimage_singleton (ρ (genericPoint Y))).eq_of_specializes
      (genericPoint_spec Y |>.specializes trivial) rfl hρ
  have hs := closure_minimal (Set.singleton_subset_iff.mpr (he.symm ▸ hz :
    genericPoint Y ∈ Z)) hc
  rw [genericPoint_closure] at hs
  exact hp (Set.eq_univ_of_univ_subset hs)

def affinePoint (p : ℚ × ℚ) : sp ℚ ⟶ sp Binary :=
  spMap (MvPolynomial.eval ![p.1,p.2])

theorem polynomial_on_chart {S : Scheme.{0}} (j : sp Binary ⟶ S) [IsDominant j]
    (C : Set S) (hc : IsClosed C) (hp : C ≠ Set.univ) :
    ∃ H : Binary, H ≠ 0 ∧ ∀ p : ℚ × ℚ, j (supp (affinePoint p)) ∈ C → atPair H p = 0 := by
  let D : Set (PrimeSpectrum Binary) := j ⁻¹' C
  have hd : IsClosed D := hc.preimage j.continuous
  have hne : D ≠ Set.univ := by
    intro h
    have hs : Set.range j ⊆ C := by
      rintro _ ⟨x,rfl⟩
      exact (show x ∈ D from h.symm ▸ Set.mem_univ _)
    have hh := closure_minimal hs hc
    rw [j.denseRange.closure_range] at hh
    exact hp (Set.eq_univ_of_univ_subset hh)
  obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus D).mp hd
  obtain ⟨H,hh,hn⟩ : ∃ H ∈ s, H ≠ 0 := by
    by_contra! he
    apply hne
    rw [hs, Set.eq_univ_iff_forall]
    intro x
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    intro y hy
    rw [he y hy]
    exact x.asIdeal.zero_mem
  refine ⟨H,hn,fun p h => ?_⟩
  change supp (affinePoint p) ∈ D at h
  rw [hs] at h
  have hm := (PrimeSpectrum.mem_zeroLocus _ _).mp h hh
  change atPair H p ∈ IsLocalRing.maximalIdeal ℚ at hm
  rwa [(IsLocalRing.maximalIdeal ℚ).eq_bot_of_prime, Ideal.mem_bot] at hm

/-- Geometric data on a projective cover. Only rational liftability of
the indicated affine points is needed. No density assertion is assumed. -/
def HasModel (f : Binary) (g : RatFunc ℚ) : Prop :=
  ∃ (Y S : Scheme.{0}) (π : Y ⟶ sp ℚ) (ρ : Y ⟶ S) (j : sp Binary ⟶ S),
    GeometricallyIntegral π ∧ Projective π ∧ 0 < topologicalKrullDim Y ∧
    GeneralType π ∅ ∧ IsFinite ρ ∧ IsDominant j ∧
    ∀ᶠ t in (cofinite : Filter ℚ), ∀ p : ℚ × ℚ, atPair f p = ev t g →
      ∃ q : sp ℚ ⟶ Y, q ≫ π = 𝟙 (sp ℚ) ∧ q ≫ ρ = affinePoint p ≫ j

theorem equation_of_model (bl : WeakBombieriLangRat) {f : Binary} {g : RatFunc ℚ}
    (model : HasModel f g) :
    ∃ H : Binary, H ≠ 0 ∧ ∀ᶠ t in (cofinite : Filter ℚ), ∀ p : ℚ × ℚ,
      atPair f p = ev t g → atPair H p = 0 := by
  obtain ⟨Y,S,π,ρ,j,hgi,hproj,hd,hgt,hρ,hj,h⟩ := model
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨Z,hc,hp,hZ⟩ := bl π hproj hd hgt
  obtain ⟨h1,h2⟩ := proper_image ρ Z hc hp
  obtain ⟨H,hn,hH⟩ := polynomial_on_chart j _ h1 h2
  refine ⟨H,hn,?_⟩
  filter_upwards [h] with t ht
  intro p he
  obtain ⟨q,hq,hp'⟩ := ht p he
  apply hH
  refine ⟨supp q, hZ q hq ⟨_,rfl⟩, ?_⟩
  exact congrArg (fun r : sp ℚ ⟶ S => supp r) hp'

end
end MO21003
#print axioms MO21003.equation_of_model
