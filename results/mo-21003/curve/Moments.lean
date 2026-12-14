import InfinityLattice
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Localization.Module

/-!
# Trace representation of linear forms from the principal-parts quotient

The chart and its integral closures are those of Guanghao Li's
riemann-roch-function-fields, dbca5beed1da77e2ecd1eec207d0451fa57e8aa6.
-/

open scoped Polynomial RatFunc WithZero nonZeroDivisors
open FunctionField FunctionField.Chart

noncomputable section
namespace MO21003.InfinityLattice

variable (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

/-- Coefficient interface for the trace representative. -/
def Represents (ℓ : Module.Dual k K) (h : K) : Prop :=
  ∀ z : K, z ∈ ringOfIntegers k K → ∃ p : k[X],
    Algebra.trace k⟮X⟯ K (h*z) = algebraMap k[X] k⟮X⟯ p ∧
    ∀ j : ℕ, p.coeff j = ℓ (tK k K ^ (j+1) * z)

/-- The necessary strict integrality at infinity. -/
def AtInfinity (h : K) : Prop :=
  ∀ z : K, z ∈ infiniteIntegers k K →
    Algebra.trace k⟮X⟯ K (h*z) / tRatFunc k ^ 2 ∈ inftyValuationSubring k

local notation "O" => inftyValuationSubring k
local notation "Z" => infiniteIntegers k K
local notation "Rg" => ringOfIntegers k K

omit [Algebra k K] [IsScalarTower k k[X] K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem clear_finite (z : K) :
    ∃ q : k[X], q ≠ 0 ∧ algebraMap k[X] K q * z ∈ ringOfIntegers k K := by
  obtain ⟨q,hq⟩ := IsIntegral.exists_multiple_integral_of_isLocalization k[X]⁰ z
    (Algebra.IsIntegral.isIntegral (R := k⟮X⟯) z)
  rw [Submonoid.smul_def, Algebra.smul_def] at hq
  exact ⟨q,mem_nonZeroDivisors_iff_ne_zero.mp q.property,hq⟩

omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem clear_infinity (z : K) :
    ∃ n : ℕ, tK k K ^ n * z ∈ infiniteIntegers k K := by
  obtain ⟨q,hq⟩ := IsIntegral.exists_multiple_integral_of_isLocalization O⁰ z
    (Algebra.IsIntegral.isIntegral (R := k⟮X⟯) z)
  have ht : Irreducible (tA k) := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (by
      intro h
      have h' : tRatFunc k = 0 := congrArg (fun a : O => a.val) h
      exact (one_div_ne_zero RatFunc.X_ne_zero) h')
    (maximalIdeal_infty_eq_span_t k)
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (mem_nonZeroDivisors_iff_ne_zero.mp q.property) ht
  rw [Submonoid.smul_def, Algebra.smul_def, hu] at hq
  have hm := (Z).mul_mem ((Z).algebraMap_mem (↑u⁻¹ : O))
    (show algebraMap O K (↑u * tA k ^ n) * z ∈ Z from hq)
  rw [← mul_assoc, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul, map_pow] at hm
  exact ⟨n,hm⟩

section
omit [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [Algebra.IsSeparable k⟮X⟯ K]

/-- Every moment sequence is eventually zero by the infinite-place lattice. -/
theorem finite_support (ℓ : Module.Dual k K) (hz : ∀ z : K, z ∈ Z → ℓ z = 0) (z : K) :
    (Function.support fun j : ℕ => ℓ (tK k K ^ (j+1) * z)).Finite := by
  obtain ⟨n,hn⟩ := clear_infinity k K z
  apply (Set.finite_Iio n).subset
  intro j hj
  change j < n
  by_contra! h
  apply hj
  apply hz
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le h)
  change j + 1 = n + m at hm
  rw [hm, add_comm, pow_add, mul_assoc]
  exact (Z).mul_mem ((Z).pow_mem ((Z).algebraMap_mem (tA k)) m) hn

/-- The coefficient of degree j samples the functional on s^(j+1) z. -/
def moments (ℓ : Module.Dual k K) (hz : ∀ z : K, z ∈ Z → ℓ z = 0) (z : K) : k[X] :=
  .ofFinsupp <| .ofCoeff <| .ofSupportFinite _ (finite_support k K ℓ hz z)

theorem coeff_moments (ℓ : Module.Dual k K) (hz : ∀ z : K, z ∈ Z → ℓ z = 0)
    (z : K) (j : ℕ) :
    (moments k K ℓ hz z).coeff j = ℓ (tK k K ^ (j+1) * z) := rfl

theorem moments_add (ℓ : Module.Dual k K) (hz : ∀ z : K, z ∈ Z → ℓ z = 0)
    (z u : K) : moments k K ℓ hz (z+u) = moments k K ℓ hz z + moments k K ℓ hz u := by
  ext j
  rw [Polynomial.coeff_add, coeff_moments, coeff_moments, coeff_moments, mul_add, map_add]

theorem moments_X (ℓ : Module.Dual k K) (hz : ∀ z : K, z ∈ Z → ℓ z = 0)
    {z : K} (h : ℓ z = 0) :
    moments k K ℓ hz (XK k K * z) = Polynomial.X * moments k K ℓ hz z := by
  ext j
  rw [coeff_moments, pow_succ, mul_assoc _ (tK k K), ← mul_assoc (tK k K) (XK k K),
    tK_mul_XK, one_mul]
  cases j with
  | zero => rw [pow_zero, one_mul, h, Polynomial.coeff_X_mul_zero]
  | succ j => rw [Polynomial.coeff_X_mul, coeff_moments]

end

omit [Algebra.IsSeparable k⟮X⟯ K] in
theorem moments_smul (ℓ : Module.Dual k K) (ha : ∀ z : K, z ∈ Rg → ℓ z = 0)
    (hz : ∀ z : K, z ∈ Z → ℓ z = 0) {z : K} (h : z ∈ Rg) (f : k[X]) :
    moments k K ℓ hz (algebraMap k[X] K f * z) = f * moments k K ℓ hz z := by
  induction f using Polynomial.induction_on with
  | C c =>
    have he : algebraMap k[X] K (Polynomial.C c) = algebraMap k K c :=
      (IsScalarTower.algebraMap_apply k k[X] K c).symm
    ext j
    rw [he, ← Algebra.smul_def, Polynomial.coeff_C_mul, coeff_moments, coeff_moments,
      mul_smul_comm, map_smul, smul_eq_mul]
  | add p q hp hq => rw [map_add, add_mul, add_mul, moments_add, hp, hq]
  | monomial n c hp =>
    let p := Polynomial.C c * Polynomial.X ^ n
    have he : algebraMap k[X] K Polynomial.X = XK k K := by
      rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K, RatFunc.algebraMap_X]
      rfl
    have hh := ha _ ((Rg).mul_mem ((Rg).algebraMap_mem p) h)
    rw [pow_succ, ← mul_assoc, map_mul, he, mul_comm _ (XK k K),
      mul_assoc, moments_X k K ℓ hz hh, hp]
    ac_rfl

def momentsLinear (ℓ : Module.Dual k K) (ha : ∀ z : K, z ∈ Rg → ℓ z = 0)
    (hz : ∀ z : K, z ∈ Z → ℓ z = 0) : Rg →ₗ[k[X]] k[X] where
  toFun z := moments k K ℓ hz z
  map_add' z u := moments_add k K ℓ hz z u
  map_smul' f z := by
    change moments k K ℓ hz ((Rg).val (f • z)) = f * moments k K ℓ hz z
    rw [map_smul, Algebra.smul_def]
    exact moments_smul k K ℓ ha hz z.property f

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- Extend an integral linear form by an integral basis, then represent
its extension by the trace pairing of the separable chart. -/
theorem represent_linear (p : Rg →ₗ[k[X]] k[X]) :
    ∃ h : K, ∀ z : Rg,
      Algebra.trace k⟮X⟯ K (h*(z : K)) = algebraMap k[X] k⟮X⟯ (p z) := by
  have := IsIntegralClosure.isLocalization k[X] k⟮X⟯ K (Rg)
  let B := Module.Free.chooseBasis k[X] (Rg)
  let B' := B.localizationLocalization k⟮X⟯ k[X]⁰ K
  let g : Module.Dual k⟮X⟯ K :=
    B'.constr k⟮X⟯ (fun i => algebraMap k[X] k⟮X⟯ (p (B i)))
  have hs : (g.restrictScalars k[X]).comp (Rg).val.toLinearMap =
      (Algebra.linearMap k[X] k⟮X⟯).comp p := by
    apply B.ext
    intro i
    change g (algebraMap (Rg) K (B i)) = algebraMap k[X] k⟮X⟯ (p (B i))
    rw [← B.localizationLocalization_apply k⟮X⟯ k[X]⁰ K]
    exact B'.constr_basis k⟮X⟯ _ i
  let T := Algebra.traceForm k⟮X⟯ K
  let e := T.toDual (traceForm_nondegenerate k⟮X⟯ K)
  refine ⟨e.symm g,fun z => ?_⟩
  change e (e.symm g) (z : K) = _
  rw [e.apply_symm_apply]
  exact DFunLike.congr_fun hs z

local instance : DecidableEq k⟮X⟯ := Classical.decEq _

theorem polynomial_val {q : k[X]} (hq : q ≠ 0) :
    RatFunc.inftyValuation k (algebraMap k[X] k⟮X⟯ q) = WithZero.exp (q.natDegree : ℤ) :=
  RatFunc.inftyValuation.polynomial k hq

theorem tRatFunc_val (m : ℕ) :
    RatFunc.inftyValuation k (tRatFunc k ^ m) = WithZero.exp (-(m : ℤ)) := by
  rw [map_pow, tRatFunc, RatFunc.inftyValuation.X_inv, ← WithZero.exp_nsmul,
    nsmul_eq_mul, mul_neg_one]

omit [Algebra k K] [IsScalarTower k k[X] K] [_root_.FunctionField k K]
    [Algebra.IsSeparable k⟮X⟯ K] in
theorem t_pow_mul_integral {q : k[X]} (hq : q ≠ 0) {m : ℕ} (hm : q.natDegree ≤ m)
    {z : K} (hz : z ∈ Z) : tK k K ^ m * (algebraMap k[X] K q * z) ∈ Z := by
  have he : tRatFunc k ^ m * algebraMap k[X] k⟮X⟯ q ∈ O := by
    rw [Valuation.mem_valuationSubring_iff, map_mul, tRatFunc_val, polynomial_val k hq,
      ← WithZero.exp_add]
    exact WithZero.exp_le_exp.mpr (show -(m : ℤ) + q.natDegree ≤ 0 by omega)
  have hh := (Z).mul_mem ((Z).algebraMap_mem (⟨_,he⟩ : O)) hz
  change algebraMap k⟮X⟯ K (tRatFunc k ^ m * algebraMap k[X] k⟮X⟯ q) * z ∈ Z at hh
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, mul_assoc] at hh
  exact hh

omit [Algebra.IsSeparable k⟮X⟯ K] [IsScalarTower k k[X] K] in
/-- Clearing a finite denominator q on z shows the trace numerator has
degree at most deg(q) − 2 whenever z is integral at infinity. -/
theorem atInfinity_of_represents {ℓ : Module.Dual k K} {h : K}
    (hr : Represents k K ℓ h) (hz : ∀ z : K, z ∈ Z → ℓ z = 0) :
    AtInfinity k K h := by
  intro z hZ
  obtain ⟨q,hq,hqz⟩ := clear_finite k K z
  obtain ⟨p,hp,hc⟩ := hr _ hqz
  have he : h * (algebraMap k[X] K q * z) =
      algebraMap k[X] k⟮X⟯ q • (h*z) := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_left_comm]
  rw [he, map_smul, smul_eq_mul] at hp
  rw [Valuation.mem_valuationSubring_iff, map_div₀, tRatFunc_val,
    div_le_one₀ WithZero.exp_pos]
  apply (mul_le_mul_iff_right₀ (show 0 <
    RatFunc.inftyValuation k (algebraMap k[X] k⟮X⟯ q) from
      (polynomial_val k hq).symm ▸ WithZero.exp_pos)).mp
  rw [← map_mul, hp, polynomial_val k hq]
  by_cases hp₀ : p = 0
  · rw [hp₀,map_zero,map_zero]
    exact zero_le
  have hdeg : ¬ q.natDegree ≤ p.natDegree + 1 := by
    intro hm
    apply Polynomial.leadingCoeff_ne_zero.mpr hp₀
    exact (hc _).trans (hz _ (t_pow_mul_integral k K hq hm hZ))
  rw [polynomial_val k hp₀, ← WithZero.exp_add]
  apply WithZero.exp_le_exp.mpr
  omega

theorem exists_representative (ℓ : Module.Dual k K)
    (ha : ∀ z : K, z ∈ ringOfIntegers k K → ℓ z = 0)
    (hz : ∀ z : K, z ∈ infiniteIntegers k K → ℓ z = 0) :
    ∃ h : K, Represents k K ℓ h ∧ AtInfinity k K h := by
  obtain ⟨h,hh⟩ := represent_linear k K (momentsLinear k K ℓ ha hz)
  have hr : Represents k K ℓ h := by
    intro z hZ
    exact ⟨moments k K ℓ hz z, hh ⟨z,hZ⟩, coeff_moments k K ℓ hz z⟩
  exact ⟨h,hr,atInfinity_of_represents k K hr hz⟩

end MO21003.InfinityLattice
#print axioms MO21003.InfinityLattice.clear_infinity
#print axioms MO21003.InfinityLattice.clear_finite
#print axioms MO21003.InfinityLattice.represent_linear
#print axioms MO21003.InfinityLattice.exists_representative
