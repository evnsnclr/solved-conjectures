import Residue
import Mathlib.Algebra.Field.MinimalAxioms

/-!
Dedekind completeness entails the Archimedean property and makes the
standard-part homomorphism surjective. The exponential comparison
then uses the previously established real limit computation.
-/
noncomputable section
namespace TarskiCross
open ArchimedeanClass

variable {R : Type} [Field R] [LinearOrder R] [IsOrderedRing R]

def Cuts (R : Type) [Field R] [LinearOrder R] : Prop :=
  ∀ s : Set R, s.Nonempty → BddAbove s →
    ∃ a : R, (∀ x ∈ s, x ≤ a) ∧ ∀ ε : R, 0 < ε → ∃ x ∈ s, a < x + ε

theorem Cuts.arch (h : Cuts R) : Archimedean R := by
  apply archimedean_iff_nat_lt.mpr
  by_contra! hn
  obtain ⟨b,hb⟩ := hn
  obtain ⟨a,ha,hs⟩ := h (Set.range Nat.cast) (Set.range_nonempty _)
    ⟨b, Set.forall_mem_range.mpr hb⟩
  obtain ⟨_, ⟨n,rfl⟩,hlt⟩ := hs 1 one_pos
  exact hlt.not_ge (ha _ ⟨n+1,Nat.cast_succ n⟩)

theorem Cuts.lub (h : Cuts R) (s : Set R) (hn : s.Nonempty) (hb : BddAbove s) :
    ∃ a, IsLUB s a := by
  obtain ⟨a,ha,hs⟩ := h s hn hb
  refine ⟨a,fun x hx => ha x hx,?_⟩
  intro y hy
  by_contra! hlt
  obtain ⟨x,hx,hx'⟩ := hs (a-y) (sub_pos.mpr hlt)
  apply hx'.not_ge
  rw [← le_sub_iff_add_le,sub_sub_cancel]
  exact hy hx

theorem part_nonneg [Archimedean R] (x : R) : 0 ≤ mk x :=
  mk_map_nonneg_of_archimedean (OrderRingHom.id R) x

theorem part_strict [Archimedean R] : StrictMono (stdPart : R → ℝ) := by
  intro x y h
  refine (stdPart_monotoneOn (part_nonneg x) (part_nonneg y) h.le).lt_of_ne ?_
  intro e
  have hzero : stdPart (x-y) = 0 := by
    rw [stdPart_sub (part_nonneg x) (part_nonneg y), sub_eq_zero]
    exact e
  exact (stdPart_eq_zero.mp hzero) (mk_eq_zero_of_archimedean (sub_ne_zero.mpr h.ne))

theorem Cuts.onto (h : Cuts R) : Function.Surjective (stdPart : R → ℝ) := by
  have := h.arch
  have hm := part_strict (R := R)
  intro y
  let S : Set R := {x | stdPart x ≤ y}
  obtain ⟨q,hq⟩ := exists_rat_lt y
  obtain ⟨r,hr⟩ := exists_rat_gt y
  have hn : S.Nonempty := ⟨q, by simpa only [S,Set.mem_ofPred_eq,stdPart_ratCast] using hq.le⟩
  have hb : BddAbove S := by
    refine ⟨r, fun x hx => hm.le_iff_le.mp ?_⟩
    rw [stdPart_ratCast]
    exact le_trans hx hr.le
  obtain ⟨a,ha⟩ := h.lub S hn hb
  refine ⟨a, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hlt
    have hub : (p : R) ∈ upperBounds S := by
      intro x hx
      apply hm.le_iff_le.mp
      rw [stdPart_ratCast]
      exact le_trans hx hp.le
    have hle := hm.monotone (ha.2 hub)
    rw [stdPart_ratCast] at hle
    exact hp'.not_ge hle
  · by_contra! hlt
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hlt
    have hmem : (p : R) ∈ S := by simpa only [S,Set.mem_ofPred_eq,stdPart_ratCast] using hp'.le
    have hle := hm.monotone (ha.1 hmem)
    rw [stdPart_ratCast] at hle
    exact hp.not_ge hle

end TarskiCross
#print axioms TarskiCross.Cuts.onto
