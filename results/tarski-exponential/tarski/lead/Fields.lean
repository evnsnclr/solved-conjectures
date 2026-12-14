import Base
import Residue

/-! Recover the ordered field structure of every model of the finite
base, compatibly with all seven function/relation interpretations. -/

noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

variable {M : Type*} [L.Structure M]

/-- Agreement of the six ordered-ring symbols with the inferred field and order. -/
structure Agrees (M : Type*) [L.Structure M] [Field M] [LinearOrder M] : Prop where
  zero : zeroR M = 0
  one : oneR M = 1
  add : ∀ a b : M, plus a b = a + b
  neg : ∀ a : M, Structure.funMap (L := L) fNeg ![a] = -a
  mul : ∀ a b : M, times a b = a * b
  le : ∀ a b : M, leR a b ↔ a ≤ b

theorem exp_laws [Field M] [LinearOrder M] (ha : Agrees M) (h : Laws M) : ExpLaws (E : M → M) := by
  simp only [Laws, ltR, ha.le, ha.zero, ha.one, ha.add, ha.mul, not_le] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,h0,_⟩ := h 0 0 0
    exact h0
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,ha,_⟩ := h x y 0
    exact ha
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h x 0 0
    exact hp
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hi,_⟩ := h x y 0
    exact hi
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ho,_⟩ := h x 0 0
    exact ho
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := h x 0 0
    exact ht

@[instance_reducible] def orderOfLaws (h : Laws M) : LinearOrder M where
  le := leR
  le_refl x := (h x x x).1
  le_trans x y z := (h x y z).2.2.1
  le_antisymm x y := (h x y x).2.1
  le_total x y := or_iff_not_imp_left.mpr (h x y x).2.2.2.1
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem field_exists (hm : M ⊨ base) :
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsOrderedRing M), Agrees M ∧ ExpLaws (E : M → M) := by
  obtain ⟨h,hf⟩ := (base_iff M).mp hm
  let : Language.ring.Structure M := incl.reduct M
  have : M ⊨ Theory.field := (incl.onTheory_model (M := M) Theory.field).mp hf
  let : Field M := FirstOrder.Field.fieldOfModelField M
  let : LinearOrder M := orderOfLaws h
  have ha : Agrees M := ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  have hz : ZeroLEOneClass M := ⟨(h 0 0 0).2.2.2.2.2.1⟩
  have had : IsOrderedAddMonoid M := by
    constructor
    · intro x y hxy z
      rw [add_comm x z, add_comm y z]
      exact (h x y z).2.2.2.2.1 hxy
    · intro x y hxy z
      exact (h x y z).2.2.2.2.1 hxy
  have hor := IsOrderedRing.of_mul_nonneg (R := M) fun x y => (h x y 0).2.2.2.2.2.2.1
  exact ⟨inferInstance,inferInstance,hor,ha,exp_laws ha h⟩

end TarskiDC
