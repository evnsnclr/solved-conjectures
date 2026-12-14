import Filtration
import Wronskian
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Constructing the equation at the generic point

Use a separating parameter and a basis containing both one and the
parameter. The Wronskian gives a linear equation with exact jet order.
-/

open FunctionField.Chart OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Polynomial RatFunc IntermediateField
namespace MO21003.PoleFiltration
variable (k K : Type) [Field k] [Field K] [Algebra k K]

theorem field_parameter [CharZero K] (ht : Algebra.trdeg k K = 1)
    (hc : ∀ z : K, IsAlgebraic k z → z ∈ Set.range (algebraMap k K))
    (x : K) (hx : Transcendental k x) :
    ∃ D : Derivation k K K, D x = 1 ∧
      (∀ y, D y = 0 → ∃ c : k, y = algebraMap k K c) ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) K := by
  have h (z : K) (hz : Transcendental k z) :
      Algebra.IsAlgebraic (IntermediateField.adjoin k {z}) K := by
    have hi : AlgebraicIndependent k (fun _ : Unit => z) :=
      algebraicIndependent_unique_type_iff.mpr hz
    have hb := hi.isTranscendenceBasis_of_trdeg_le (by rw [ht]; simp) (by rw [ht]; simp)
    have hset : Set.range (fun _ : Unit => z) = {z} := by ext; simp
    have he := hb.isAlgebraic_field
    rwa [hset] at he
  have hi : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨D,hD⟩ := derivation_of_independent hi (fun _ => 1)
  refine ⟨D,hD (),?_,h x hx⟩
  intro y hy
  have hy' : IsAlgebraic k y := by
    by_contra hn
    have := h y hn
    have he : D x = 0 := deriv_zero_of_isAlgebraic_adjoin
      (s := {y}) (Algebra.IsAlgebraic.isAlgebraic x) (by simpa using hy)
    exact one_ne_zero ((hD ()).symm.trans he)
  obtain ⟨c,hc'⟩ := hc y hy'
  exact ⟨c,hc'.symm⟩

variable [Algebra k[X] K] [Algebra (RatFunc k) K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K]
  [FunctionField.IsFullConstantField k K]

theorem polar_degree_large {x : K} (hx : Transcendental k x)
    (hd : ∀ D : DivisorA k K, deg k K D ≠ 2) :
    3 ≤ deg k K (polarDivisor k K x) := by
  have := finiteDimensional_rationalSubfield k K hx
  have h := finrankAdjoin_le_deg_polar k K hx
  have hpos : 0 < Module.finrank (rationalSubfield k K x) K := Module.finrank_pos
  have h1 := hd (polarDivisor k K x)
  have h2 := hd ((2:ℕ) • polarDivisor k K x)
  rw [deg_nsmul] at h2
  omega

omit [FunctionField.IsFullConstantField k K] in
theorem basis_with_parameter (x : K) (hx : Transcendental k x) :
    ∃ (ι : Type) (_ : Fintype ι) (z : Module.Basis ι k (V k K x 1)) (i j : ι),
      (z i).val = 1 ∧ z j = parameter k K x := by
  let u : V k K x 1 := ⟨1,mono k K x (Nat.zero_le 1) (by
    rw [V,zero_smul]
    exact memRRspace.one_mem k K)⟩
  have hu : u ≠ 0 := fun h => one_ne_zero (α := K) (congrArg Subtype.val h)
  have hp : ∀ c : k, c • u ≠ parameter k K x := by
    intro c he
    apply hx
    have hc : c • (1 : K) = x := congrArg Subtype.val he
    rw [Algebra.smul_def,mul_one] at hc
    rw [← hc]
    exact isAlgebraic_algebraMap c
  have ha := linearIndepOn_id_pair hu hp
  let b := Module.Basis.extend ha
  have hsub := ha.subset_extend (Set.subset_univ _)
  refine ⟨_,FiniteDimensional.fintypeBasisIndex b,b,
    ⟨u,hsub (by simp)⟩,⟨parameter k K x,hsub (by simp)⟩,?_,?_⟩
  · simp only [b,Module.Basis.extend_apply_self]; rfl
  · exact Module.Basis.extend_apply_self ha _

end MO21003.PoleFiltration
#print axioms MO21003.PoleFiltration.field_parameter
#print axioms MO21003.PoleFiltration.basis_with_parameter
