/-
SPDX-License-Identifier: Apache-2.0
Dimension calculation adapted for ℚ from OpenAI's private lemma Volume.trdeg,
OAI/NumberTheory/Vojta/Geometry/LineBundle/Volume.lean lines 67–80,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
See ../../lean/LICENSE-OpenAI-Lean.
-/
import GenericCover
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Vojta.Geometry.Scheme.IntegralSaturation
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension

/-! # The model has dimension two, and independent ratios suffice -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open Geometry.Volume
open scoped TensorProduct nonZeroDivisors
namespace MO21003
noncomputable section

theorem plane_trdeg : Algebra.trdeg ℚ K2 = 2 := by
  have ha : Algebra.IsAlgebraic Binary K2 := IsLocalization.isAlgebraic K2 Binary⁰
  rw [← trdeg_add_eq ℚ Binary, trdeg_eq_zero_iff.2 ha, add_zero]
  simp [Binary]

theorem cover_trdeg {f : Binary} [Algebra (base f) (RatFunc ℚ)]
    [Algebra.IsAlgebraic (base f) (RatFunc ℚ)]
    (hf : IsField (K2 ⊗[base f] RatFunc ℚ)) :
    letI := hf.toField
    Algebra.trdeg ℚ (K2 ⊗[base f] RatFunc ℚ) = 2 := by
  let := hf.toField
  have ha : Algebra.IsAlgebraic K2 (K2 ⊗[base f] RatFunc ℚ) := inferInstance
  rw [← trdeg_add_eq ℚ K2, trdeg_eq_zero_iff.2 ha, add_zero, plane_trdeg]

variable {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp ℚ)

theorem functionField_dimension [IsProper π] :
    letI := π.spFn.toAlgebra
    Algebra.trdeg ℚ Y.Fn = dim Y := by
  let := π.spFn.toAlgebra
  let x := genericPoint Y
  let r : Y.Fn →+* Y.residueField x := IsLocalRing.residue (Y.Os x)
  have h : (dim Y : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec Y).specializes trivial))
  have eq : Y.ptRes x = Y.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := Y.Os x)),
    add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

def IndependentForms : Prop :=
  letI := π.spFn.toAlgebra
  let L := Geometry.canonical π
  ∃ (s : Y.Raw) (w : Fin 2 → Y.Raw) (x : Fin 2 → Y.Fn),
    L.Reg s ∧ Y.atGen s ≠ 0 ∧ (∀ i, L.Reg (w i)) ∧
    (∀ i, Y.atGen (w i) = x i * Y.atGen s) ∧ AlgebraicIndependent ℚ x

theorem surface_of_forms (hp : Projective π) [Smooth π]
    (hd : letI := π.spFn.toAlgebra; Algebra.trdeg ℚ Y.Fn = 2)
    (h : IndependentForms π) :
    topologicalKrullDim Y = 2 ∧ GeneralType π ∅ := by
  let := π.spFn.toAlgebra
  have := (Comparison.projective_iff _).mp hp
  have := IsProjective.isProper π
  constructor
  · have hx : (dim Y : Cardinal) = 2 := (functionField_dimension π).symm.trans hd
    have he : dim Y = 2 := by exact_mod_cast hx
    rw [← coe_dim π, he]
    norm_num
  · obtain ⟨s,w,x,hs,h0,hw,hx,ha⟩ := h
    refine general_type_of_ratios π hp ⟨s,w,x,hs,h0,hw,hx,?_⟩
    exact ha.isTranscendenceBasis_of_trdeg_le (by rw [hd]; simp) (by rw [hd]; simp)

end
end MO21003
#print axioms MO21003.surface_of_forms
