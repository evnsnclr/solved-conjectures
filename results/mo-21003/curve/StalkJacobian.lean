import TaylorOrder
import Wedge

/-!
# The Jacobian and uniformizer at a surface DVR

The derivation in the second coordinate comes from the alternating
volume formula. Multiplying by the canonical change-of-frame coefficient
makes the resulting biderivation integral on the local ring.
The unit proof for natural numbers adapts OpenAI/math
0a7d702ba75db81ba09de7600adeefcd637588c1, Geometry/LogDifferential/Isometry.lean,
`Dlog.val_nat`.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle

namespace MO21003

variable {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ Sp ℚ}

local instance (p : Y) : IsDomain (Y.Os p) :=
  inferInstanceAs (IsDomain (Y.presheaf.stalk p))

/-- The local biderivation and DVR data required by `TaylorOrder.jacobian_le`. -/
theorem stalk_data (h : SmoothN π 2) (p : Y) [IsDiscreteValuationRing (Y.Os p)] :
    letI := π.spFn.toAlgebra
    let V := (stalkValuation p).valuation
    (∀ n : ℕ, n ≠ 0 → V (n : Y.Fn) = 1) ∧
    ∃ u : Y.Fn, TaylorOrder.Uniformizer V u ∧
    ∃ J : Y.Fn → Derivation ℚ Y.Fn Y.Fn,
      (∀ x y, J x y = (canonical π).coeff p * h.genericVolume ![x,y]) ∧
      (∀ x y, J x y = -J y x) ∧ (∀ x, J x x = 0) ∧
      (∀ x y, V x ≤ 1 → V y ≤ 1 → V (J x y) ≤ 1) := by
  let := π.spFn.toAlgebra
  let O := stalkValuation p
  have hv (x : Y.Fn) : O.valuation x ≤ 1 ↔ x ∈ Y.fnLocal p := O.valuation_le_one_iff x
  constructor
  · intro n hn
    let f := π.spFn.codRestrict O (π.spFn_mem p)
    have hu : IsUnit (f (n : ℚ)) :=
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map f
    have he : O.valuation (π.spFn (n : ℚ)) = 1 := (O.valuation_eq_one_iff _).mp hu
    rw [map_natCast] at he
    exact he
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (Y.Os p)
  have hr (z : Y.Fn) : O.valuation z ≤ 1 ↔ z ∈ Set.range (algebraMap (Y.Os p) Y.Fn) := by
    rw [hv, Y.algebraMap_fn]
    rfl
  have hu' := TaylorOrder.Uniformizer.of_dvr (O := Y.Os p) O.valuation hr hu
  refine ⟨Y.toFn p u,hu',?_⟩
  choose δ hδ using volume_derivation h
  let J : Y.Fn → Derivation ℚ Y.Fn Y.Fn := fun x => (-(canonical π).coeff p) • δ x
  have hJ (x y : Y.Fn) : J x y = (canonical π).coeff p * h.genericVolume ![x,y] := by
    unfold J
    rw [Derivation.smul_apply, smul_eq_mul, hδ, volume_swap h y x, neg_mul_neg]
  refine ⟨J,hJ,?_,?_,?_⟩
  · intro x y
    rw [hJ, hJ, volume_swap h x y, mul_neg]
  · intro x
    rw [hJ, volume_self, mul_zero]
  · intro x y hx hy
    apply (hv _).mpr
    rw [hJ]
    have hreg := regular_volume_pair h (one_mem (Y.fnLocal p)) ((hv x).mp hx) ((hv y).mp hy)
    rw [one_mul] at hreg
    exact hreg

end MO21003

#print axioms MO21003.stalk_data
