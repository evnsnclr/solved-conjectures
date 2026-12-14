import CoverField
import Surface
import Mathlib.NumberTheory.FunctionField

/-!
# Separating parameters on the generic fibre

The chart has the two algebra structures and scalar towers used by
Guanghao Li's function-field Riemann–Roch theorem. We construct them in
Mathlib independently of that theorem. The pencil field is the full
constant field under the separate primitive-pencil assumption.
-/

open scoped nonZeroDivisors
namespace MO21003
noncomputable section

private theorem parameter_field_trdeg (k : Type) [Field k] :
    Algebra.trdeg k (RatFunc k) = 1 := by
  have ha : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic (RatFunc k) (Polynomial k)⁰
  rw [← trdeg_add_eq k (Polynomial k), trdeg_eq_zero_iff.2 ha, add_zero,
    Polynomial.trdeg_of_isDomain]

private theorem parameter_adjoin_trdeg {k K : Type} [Field k] [Field K] [Algebra k K]
    {x : K} (hx : Transcendental k x) :
    Algebra.trdeg k (IntermediateField.adjoin k {x}) = 1 :=
  (RatFunc.algEquivOfTranscendental x hx).trdeg_eq.symm.trans (parameter_field_trdeg k)

theorem pencil_trdeg {f : Binary} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    Algebra.trdeg (base f) K2 = 1 := by
  let : Algebra ℚ (base f) := (base f).algebra'
  have h : Algebra.trdeg ℚ (base f) = 1 := parameter_adjoin_trdeg (parameter_transcendental hf)
  have ha := trdeg_add_eq ℚ (base f) (A := K2)
  rw [h, plane_trdeg, add_comm] at ha
  apply Cardinal.add_one_inj.mp
  rw [ha, one_add_one_eq_two]

/-- Every transcendental element of a finitely generated function field
of transcendence degree one in characteristic zero is separating. The
last clause identifies the chart degree with the degree of the projection
to the chosen parameter. -/
theorem separating_chart_of_transcendental {k K : Type} [Field k] [Field K]
    [CharZero k] [Algebra k K] [Algebra.EssFiniteType k K]
    (hdeg : Algebra.trdeg k K = 1) (x : K) (hx : Transcendental k x) :
    ∃ (_ : Algebra (Polynomial k) K) (_ : Algebra (RatFunc k) K),
      IsScalarTower k (Polynomial k) K ∧
      IsScalarTower (Polynomial k) (RatFunc k) K ∧
      IsScalarTower k (RatFunc k) K ∧
      FunctionField k K ∧ Algebra.IsSeparable (RatFunc k) K ∧
      algebraMap (RatFunc k) K RatFunc.X = x ∧
      Module.finrank (RatFunc k) K = Module.finrank (IntermediateField.adjoin k {x}) K := by
  let i := RatFunc.algEquivOfTranscendental x hx
  let a := (IntermediateField.adjoin k {x}).val.comp i.toAlgHom
  let : Algebra (RatFunc k) K := a.toRingHom.toAlgebra
  have hrt : IsScalarTower k (RatFunc k) K :=
    IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let : Algebra (Polynomial k) K :=
    ((algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  have hpt : IsScalarTower (Polynomial k) (RatFunc k) K :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hpk : IsScalarTower k (Polynomial k) K :=
    IsScalarTower.to₁₂₄ k (Polynomial k) (RatFunc k) K
  have ht := trdeg_add_eq k (RatFunc k) (A := K)
  rw [parameter_field_trdeg, hdeg, add_comm] at ht
  have halg : Algebra.IsAlgebraic (RatFunc k) K := by
    apply trdeg_eq_zero_iff.mp
    apply Cardinal.add_one_inj.mp
    rw [ht, zero_add]
  have : Algebra.EssFiniteType (RatFunc k) K := .of_comp k _ _
  have hfin : FunctionField k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨_, _, hpk, hpt, hrt, hfin, inferInstance,
    RatFunc.algEquivOfTranscendental_X x hx,
    Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv (RingEquiv.refl K) rfl⟩

/-- Fixing the parameter makes the relation between chart degree and
projection degree explicit. -/
theorem pencil_chart_at {f : Binary} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    (x : K2) (hx : Transcendental (base f) x) :
    ∃ (_ : Algebra (Polynomial (base f)) K2) (_ : Algebra (RatFunc (base f)) K2),
      IsScalarTower (base f) (Polynomial (base f)) K2 ∧
      IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2 ∧
      IsScalarTower (base f) (RatFunc (base f)) K2 ∧
      FunctionField (base f) K2 ∧ Algebra.IsSeparable (RatFunc (base f)) K2 ∧
      algebraMap (RatFunc (base f)) K2 RatFunc.X = x ∧
      Module.finrank (RatFunc (base f)) K2 =
        Module.finrank (IntermediateField.adjoin (base f) {x}) K2 := by
  have : Algebra.EssFiniteType Binary K2 := .of_isLocalization _ Binary⁰
  have : Algebra.EssFiniteType ℚ K2 := .comp ℚ Binary K2
  have : Algebra.EssFiniteType (base f) K2 := .of_comp ℚ _ _
  exact separating_chart_of_transcendental (pencil_trdeg hf) x hx

/-- A separating chart exists for every nonconstant pencil. -/
theorem pencil_separating_chart {f : Binary} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    ∃ (_ : Algebra (Polynomial (base f)) K2) (_ : Algebra (RatFunc (base f)) K2),
      IsScalarTower (base f) (Polynomial (base f)) K2 ∧
      IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2 ∧
      IsScalarTower (base f) (RatFunc (base f)) K2 ∧
      FunctionField (base f) K2 ∧ Algebra.IsSeparable (RatFunc (base f)) K2 := by
  have hd := pencil_trdeg hf
  have ht : Algebra.Transcendental (base f) K2 :=
    trdeg_ne_zero_iff.mp (hd.symm ▸ one_ne_zero)
  obtain ⟨x,hx⟩ := ht.transcendental
  obtain ⟨p,r,h₁,h₂,h₃,hfin,hsep,_⟩ :=
    pencil_chart_at hf x hx
  exact ⟨p,r,h₁,h₂,h₃,hfin,hsep⟩

/-- The field condition in Li's `FunctionField.IsFullConstantField`. -/
theorem Primitive.algebraic_mem {f : Binary} (hp : Primitive f) (x : K2)
    (hx : IsAlgebraic (base f) x) : ∃ c : base f, x = algebraMap (base f) K2 c :=
  ⟨⟨x,hp x hx⟩,rfl⟩

end
end MO21003

#print axioms MO21003.separating_chart_of_transcendental
#print axioms MO21003.pencil_separating_chart
#print axioms MO21003.Primitive.algebraic_mem
