import FilteredDimension
import Filtration

/-! # The residual quotient has the polar degree of the parameter -/
open scoped TensorProduct Polynomial RatFunc
open FunctionField.Chart
namespace MO21003.PoleFiltration

variable (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k]
    [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] (RatFunc k) K]
    [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K]
    [FunctionField.IsFullConstantField k K]

theorem section_dimension (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {ι : Type} [Fintype ι]
    {a : ι → K} (ha : LinearIndependent k a)
    (z : ι → V k K x 1) (i j : ι) (hi : (z i).val = 1) (hj : z j = parameter k K x) :
    Module.finrank K (B k K x ⧸ Ideal.span {F k K a z}) =
      (deg k K (polarDivisor k K x)).toNat := by
  have hne : F k K a z ≠ 0 := by
    intro he
    have hv : intoRing k K x 1 (z i) ≠ 0 := by
      intro hz
      exact one_ne_zero (α := K) (hi.symm.trans (congrArg Subtype.val hz))
    obtain ⟨d,hd'⟩ := Module.Projective.exists_dual_ne_zero k hv
    have hh := congrArg ((TensorProduct.rid k K).toLinearMap.comp (d.lTensor K)) he
    simp only [F, map_sum, map_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul] at hh
    exact hd' (Fintype.linearIndependent_iff.mp ha (fun j => d (intoRing k K x 1 (z j))) hh i)
  exact filtered_dimension (Bₙ k K x) (mono_Bₙ k K x) (exhaustive_Bₙ k K x)
    (finite_Bₙ k K x) (finrank_Bₙ k K hg hd) (F k K a z)
    (mul_injective k K (x := x) hne) (mul_mem_iff k K hg hd ha z j hj)

end MO21003.PoleFiltration
#print axioms MO21003.PoleFiltration.section_dimension
