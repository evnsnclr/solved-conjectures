import PencilTransfer
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Extension of a valuation with a transcendental residue

Localize the polynomial ring over the valuation ring at the kernel of
coefficientwise reduction, then dominate that local ring.
-/

open Polynomial
namespace MO21003

variable {K L : Type*} [Field K] [Field L]

private theorem valuation_of_reduction {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* L) (hf : Function.Injective f) (g : R →+* S) :
    ∃ B : ValuationSubring L, (∀ a, B.valuation (f a) ≤ 1) ∧
      (∀ a, B.valuation (f a) = 1 ↔ g a ≠ 0) := by
  let I := RingHom.ker g
  have : I.IsPrime := RingHom.ker_isPrime g
  have h : ∀ t : I.primeCompl, IsUnit (f t) := by
    intro t
    apply isUnit_iff_ne_zero.mpr
    intro ht
    exact t.2 (show g t = 0 from by rw [hf (ht.trans (map_zero f).symm), map_zero])
  let A := Localization.AtPrime I
  let e : A →+* L := IsLocalization.lift h
  have he (a : R) : e (algebraMap R A a) = f a := IsLocalization.lift_eq h a
  obtain ⟨B, hb, hi⟩ := IsLocalRing.exists_factor_valuationRing e
  refine ⟨B, fun a => ?_, fun a => ?_⟩
  · rw [← he]
    exact (B.valuation_le_one_iff _).mpr (hb _)
  · rw [← he]
    let e' : A →+* B := e.codRestrict B.toSubring hb
    change B.valuation (e' (algebraMap R A a)) = 1 ↔ _
    have hi' : IsLocalHom e' := hi
    rw [← B.valuation_eq_one_iff, isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff A I]
    rfl

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [Algebra K L]

private theorem valuation_extends (B : ValuationSubring L)
    (hb : ∀ a : V.valuationSubring, B.valuation (algebraMap K L a) ≤ 1)
    (hu : ∀ a : V.valuationSubring, B.valuation (algebraMap K L a) = 1 ↔ IsUnit a) :
    V.IsEquiv (B.valuation.comap (algebraMap K L)) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  constructor
  · intro hx
    exact hb ⟨x,hx⟩
  intro hx
  by_contra! hn
  have hx0 : x ≠ 0 := V.pos_iff.mp (zero_lt_one.trans hn)
  have hv := (V.one_lt_val_iff hx0).mp hn
  let a : V.valuationSubring := ⟨x⁻¹,hv.le⟩
  have hne : B.valuation (algebraMap K L a) ≠ 1 := by
    rw [Ne, hu, V.valuationSubring.valuation_eq_one_iff,
      ← V.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one]
    exact hv.ne
  have hlt := lt_of_le_of_ne (hb a) hne
  exact ((B.valuation.comap (algebraMap K L)).one_lt_val_iff hx0).mpr hlt |>.not_ge hx

variable (F : Type*) [Field F] [Algebra F K] [Algebra F L] [IsScalarTower F K L]

theorem exists_generic_residue {z : L} (hz : Transcendental K z)
    (hF : ∀ a : F, V (algebraMap F K a) ≤ 1) :
    ∃ B : ValuationSubring L, V.IsEquiv (B.valuation.comap (algebraMap K L)) ∧
      GenericResidue B.valuation F z := by
  let R := V.valuationSubring
  let i := R.subtype
  let j := (algebraMap F K).codRestrict R.toSubring hF
  let f := (aeval (R := K) z).toRingHom.comp (mapRingHom i)
  let g := mapRingHom (IsLocalRing.residue R)
  have hf : Function.Injective f :=
    (transcendental_iff_injective.mp hz).comp (Polynomial.map_injective _ Subtype.val_injective)
  obtain ⟨B, hb, hu⟩ := valuation_of_reduction f hf g
  have he (a : R) : f (C a) = algebraMap K L a := by simp [f, i]
  refine ⟨B, valuation_extends V B ?_ ?_, ?_⟩
  · intro a
    rw [← he]
    exact hb _
  · intro a
    rw [← he, hu]
    simp [g]
  intro p hp
  have hmap : f (p.map j) = aeval z p := by
    change aeval z ((p.map j).map i) = _
    rw [map_map]
    change aeval z (p.map (algebraMap F K)) = _
    rw [aeval_map_algebraMap]
  rw [← hmap, hu]
  change (p.map j).map (IsLocalRing.residue R) ≠ 0
  rw [map_map]
  exact Polynomial.map_ne_zero hp


/-- A valued algebraically closed extension containing a residue-generic parameter. -/
theorem exists_generic_valued_extension (k : Type) [Field k] {E G : Type}
    [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero G] (W : Valuation E G)
    (hk : ∀ a : k, W (algebraMap k E a) ≤ 1) :
    ∃ (D Δ : Type) (_ : Field D) (_ : IsAlgClosed D) (_ : Algebra E D) (_ : Algebra k D)
      (_ : IsScalarTower k E D) (_ : LinearOrderedCommGroupWithZero Δ)
      (w : Valuation D Δ) (z : D),
      (∀ x y, w (algebraMap E D x) ≤ w (algebraMap E D y) ↔ W x ≤ W y) ∧
      GenericResidue w k z := by
  let D := AlgebraicClosure (RatFunc E)
  let z := algebraMap (RatFunc E) D RatFunc.X
  have hz : Transcendental E z :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc E) D).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨B, hB, hgen⟩ := exists_generic_residue W k hz hk
  exact ⟨D, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, B.valuation, z, fun x y => (hB x y).symm, hgen⟩

#print axioms exists_generic_valued_extension
end MO21003
