import Descent
import OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Sampling
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Relative algebraic closure from surjectivity

Bresciani reduces to geometrically integral generic fibre by Hilbert
irreducibility. We prove a field-theoretic version for polynomial pencils,
using OpenAI's univariate Hilbert sampler (openai/math, 0a7d702b).
Surjectivity supplies rational points above the sample. Clearing denominators
and normality of ℚ[X,Y] allow evaluation at those points, even when the
original rational function could have poles.
-/

open Filter Polynomial OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert

namespace MO21003
noncomputable section

abbrev K2 := FractionRing Binary

def base (f : Binary) : IntermediateField ℚ K2 :=
  IntermediateField.adjoin ℚ {algebraMap Binary K2 f}

/-- The subfield ℚ(f) is algebraically closed in ℚ(X,Y). -/
def Primitive (f : Binary) : Prop :=
  ∀ z : K2, IsAlgebraic (base f) z → z ∈ base f

/-- The minimal polynomial specializes to one with a rational root
throughout the sample. Hence it already has a root in ℚ[T], so is linear. -/
private theorem integral_from_sample {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℚ[X] A] (s : Sample ℚ[X]) (e : s.I → A →+* ℚ)
    (he : ∀ i, (e i).comp (algebraMap ℚ[X] A) = s.ev i)
    {g : A} (hg : IsIntegral ℚ[X] g) : ∃ p : ℚ[X], g = algebraMap ℚ[X] A p := by
  obtain ⟨p, hp, _⟩ := s.lift' _ (minpoly.monic hg) (fun i => e i g) (by
    apply Eventually.of_forall
    intro i
    rw [eval_map, ← he i, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero])
  have hdiv := (irreducible_X_sub_C p).dvd_symm (minpoly.irreducible hg)
    (dvd_iff_isRoot.mpr hp)
  have h := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval ℚ[X] g)
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h
  exact ⟨p, h⟩

/-- The fraction field of the polynomial ring in the parameter is ℚ(α). -/
private theorem algebraic_over_polynomial_ring {K : Type} [Field K] [Algebra ℚ K]
    [Algebra ℚ[X] K] (α : K) (hα : ∀ p : ℚ[X], algebraMap ℚ[X] K p = aeval α p)
    (hinj : Function.Injective (algebraMap ℚ[X] K)) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin ℚ {α}) z) : IsAlgebraic ℚ[X] z := by
  let E := IntermediateField.adjoin ℚ {α}
  have hm (p : ℚ[X]) : algebraMap ℚ[X] K p ∈ E := by
    exact (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨p, 1, by rw [hα, map_one, div_one]⟩
  let : Algebra ℚ[X] E := ((algebraMap ℚ[X] K).codRestrict E hm).toAlgebra
  have : IsScalarTower ℚ[X] E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul ℚ[X] E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ he => hinj (congrArg Subtype.val he)
  have : IsFractionRing ℚ[X] E := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ x.val).mp x.property
    refine ⟨p, q, Subtype.ext ?_⟩
    change x.val = algebraMap ℚ[X] K p / algebraMap ℚ[X] K q
    rw [hα, hα, h]
  exact (IsFractionRing.isAlgebraic_iff ℚ[X] E K).mpr hz

private theorem primitive_from_sample {A K : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra ℚ K]
    [Algebra ℚ[X] A] [Algebra ℚ[X] K] [IsScalarTower ℚ[X] A K]
    (s : Sample ℚ[X]) (e : s.I → A →+* ℚ)
    (he : ∀ i, (e i).comp (algebraMap ℚ[X] A) = s.ev i)
    (α : K) (hα : ∀ p : ℚ[X], algebraMap ℚ[X] K p = aeval α p) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin ℚ {α}) z) :
    z ∈ IntermediateField.adjoin ℚ {α} := by
  have hinj : Function.Injective (algebraMap ℚ[X] K) := by
    intro p q h
    rw [IsScalarTower.algebraMap_apply ℚ[X] A K, IsScalarTower.algebraMap_apply ℚ[X] A K] at h
    have h' := IsFractionRing.injective A K h
    apply sub_eq_zero.mp
    apply s.inj
    apply Eventually.of_forall
    intro i
    rw [map_sub, ← he i, RingHom.comp_apply, RingHom.comp_apply, h', sub_self]
  have h := algebraic_over_polynomial_ring α hα hinj hz
  obtain ⟨q, hq, hqz⟩ := IsAlgebraic.iff_exists_smul_integral.mp h
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral A (q • z) from hqz.tower_top)
  have hg' : IsIntegral ℚ[X] g := isIntegral_algebraMap_iff (B := K) |>.mp (hg.symm ▸ hqz)
  obtain ⟨p, hp⟩ := integral_from_sample s e he hg'
  refine (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨p, q, ?_⟩
  rw [← hα, ← hα, eq_div_iff ((map_ne_zero_iff _ hinj).mpr hq), mul_comm,
    ← Algebra.smul_def, ← hg, hp, ← IsScalarTower.algebraMap_apply]

private theorem primitive_of_surjective_in {K : Type} [Field K] [Algebra ℚ K]
    [Algebra Binary K] [IsFractionRing Binary K] (f : Binary)
    (h : Function.Surjective (atPair f)) (z : K)
    (hz : IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap Binary K f}) z) :
    z ∈ IntermediateField.adjoin ℚ {algebraMap Binary K f} := by
  let : Algebra ℚ[X] Binary := (aeval (R := ℚ) f).toRingHom.toAlgebra
  let : Algebra ℚ[X] K :=
    ((algebraMap Binary K).comp (algebraMap ℚ[X] Binary)).toAlgebra
  have : IsScalarTower ℚ[X] Binary K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let s := Univariate.sample
  choose x hx using fun i : s.I => h (s.ev i X)
  let e (i : s.I) := MvPolynomial.eval ![(x i).1, (x i).2]
  have he (i : s.I) : (e i).comp (algebraMap ℚ[X] Binary) = s.ev i := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change e i (aeval (R := ℚ) f X) = _
    rw [aeval_X]
    exact hx i
  have hα : algebraMap ℚ[X] K = (aeval (R := ℚ) (algebraMap Binary K f)).toRingHom := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change algebraMap Binary K (aeval (R := ℚ) f X) = aeval (R := ℚ) (algebraMap Binary K f) X
    rw [aeval_X, aeval_X]
  exact primitive_from_sample s e he (algebraMap Binary K f) (RingHom.congr_fun hα) hz

theorem primitive_of_surjective (f : Binary) (h : Function.Surjective (atPair f)) :
    Primitive f := primitive_of_surjective_in f h

end
end MO21003

#print axioms MO21003.primitive_of_surjective
