import GenericCover
import GeometricField
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.EssentialFiniteness

/-!
# The function field of the fourth-power base change

The parameter map identifies ℚ(f) with ℚ(g) for the nonconstant cover
g(t) = (a + b t⁴)/(1 + t⁴). Since ℚ(t) is algebraic over ℚ(g), relative
algebraic closure gives a field after base change.
-/

open Filter Polynomial IntermediateField
open scoped TensorProduct

namespace MO21003
noncomputable section

variable {f : Binary} {a b : ℚ}

theorem parameter_transcendental (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    Transcendental ℚ (algebraMap Binary K2 f) := by
  rw [transcendental_algebraMap_iff (IsFractionRing.injective Binary K2)]
  intro h
  let e : Binary →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ => (0 : ℚ))
  have hp : (minpoly ℚ f).eval (e f) = 0 := minpoly.aeval_algHom ℚ e f
  have hd := (irreducible_X_sub_C (e f)).dvd_symm (minpoly.irreducible h.isIntegral)
    (dvd_iff_isRoot.mpr hp)
  have hh := aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ f)
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hh
  exact hf (e f) hh

theorem cover_ne_constant (hab : a ≠ b) :
    ¬ ∃ c, cover a b 4 = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h := (le_cofinite_iff_eventually_ne.mp (cover_tendsto hab (by decide : 0 < 4))) c
  rw [eventually_map] at h
  obtain ⟨t, ht⟩ := h.exists
  rw [hc] at ht
  exact ht (RatFunc.eval_C _ _)

attribute [local instance 1500] RatFunc.instAlgebraOfPolynomial

attribute [-instance] DivisionRing.toRatAlgebra in
private def adjoinEquiv {L : Type} [Field L] [Algebra ℚ L] (x : L)
    (hx : Transcendental ℚ x) : RatFunc ℚ ≃+* ℚ⟮x⟯ :=
  (RatFunc.algEquivOfTranscendental x hx).toRingEquiv

def coverEquiv (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) (hab : a ≠ b) :
    base f ≃+* ℚ⟮cover a b 4⟯ :=
  (adjoinEquiv _ (parameter_transcendental hf)).symm.trans
    (adjoinEquiv _ (RatFunc.transcendental_of_ne_C _ (cover_ne_constant hab)))

@[instance_reducible] def coverAlgebra (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) (hab : a ≠ b) :
    Algebra (base f) (RatFunc ℚ) :=
  ((algebraMap ℚ⟮cover a b 4⟯ (RatFunc ℚ)).comp
    (coverEquiv hf hab).toRingHom).toAlgebra

theorem coverAlgebra_parameter (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) (hab : a ≠ b) :
    let := coverAlgebra hf hab
    algebraMap (base f) (RatFunc ℚ) (baseParameter f) = cover a b 4 := by
  let e := RatFunc.algEquivOfTranscendental _ (parameter_transcendental hf)
  let g := cover a b 4
  let d := RatFunc.algEquivOfTranscendental g (RatFunc.transcendental_of_ne_C _ (cover_ne_constant hab))
  have he : e.symm (baseParameter f) = RatFunc.X :=
    RatFunc.algEquivOfTranscendental_symm_gen _ _
  change (d (e.symm (baseParameter f))).val = g
  rw [he]
  exact RatFunc.algEquivOfTranscendental_X _ _

theorem coverAlgebra_algebraic (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) (hab : a ≠ b) :
    let := coverAlgebra hf hab
    Algebra.IsAlgebraic (base f) (RatFunc ℚ) := by
  let := coverAlgebra hf hab
  exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq (coverEquiv hf hab)
    (RingEquiv.refl (RatFunc ℚ)) rfl).mp
      (RatFunc.isAlgebraic_adjoin_simple_X' _ (cover_ne_constant hab))

theorem Primitive.cover_field (h : Primitive f) (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    (hab : a ≠ b) :
    let := coverAlgebra hf hab
    IsField (K2 ⊗[base f] RatFunc ℚ) := by
  let := coverAlgebra hf hab
  have := coverAlgebra_algebraic hf hab
  exact h.tensor_field (RatFunc ℚ)

private theorem eft_over {K E : Type} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    [Algebra K E] [Algebra.EssFiniteType ℚ E] : Algebra.EssFiniteType K E := by
  have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact .of_comp ℚ K E

theorem cover_essFiniteType [Algebra (base f) (RatFunc ℚ)] :
    Algebra.EssFiniteType ℚ (K2 ⊗[base f] RatFunc ℚ) := by
  have : Algebra.EssFiniteType Binary K2 := .of_isLocalization _ (nonZeroDivisors Binary)
  have : Algebra.EssFiniteType ℚ K2 := .comp ℚ Binary K2
  have : Algebra.EssFiniteType ℚ[X] (RatFunc ℚ) := .of_isLocalization _ (nonZeroDivisors ℚ[X])
  have : Algebra.EssFiniteType ℚ (RatFunc ℚ) := .comp ℚ ℚ[X] _
  have : Algebra.EssFiniteType (base f) (RatFunc ℚ) := eft_over
  exact .comp ℚ K2 _

theorem Primitive.cover_fg (h : Primitive f) (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    (hab : a ≠ b) :
    let := coverAlgebra hf hab
    let := (h.cover_field hf hab).toField
    (⊤ : IntermediateField ℚ (K2 ⊗[base f] RatFunc ℚ)).FG := by
  let := coverAlgebra hf hab
  let := (h.cover_field hf hab).toField
  exact IntermediateField.fg_top_iff.mpr (cover_essFiniteType (f := f))

end
end MO21003

#print axioms MO21003.coverAlgebra_parameter
#print axioms MO21003.coverAlgebra_algebraic
#print axioms MO21003.Primitive.cover_field
#print axioms MO21003.Primitive.cover_fg
