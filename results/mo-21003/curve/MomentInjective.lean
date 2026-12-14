import Moments
import Mathlib.RingTheory.Trace.Basic

/-! # Polynomial moments detect the functionals from the infinite lattice

If Qz is affine-integral, divide X^N by Q. The remainder term
X⁻ᴺ (X^N mod Q) z is integral at infinity once N is large enough.
This proves injectivity without any choice of Laurent expansions.
-/

open scoped Polynomial RatFunc
open FunctionField FunctionField.Chart Polynomial

namespace MO21003.InfinityLattice
noncomputable section

variable (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]

local notation "Z" => infiniteIntegers k K

local instance momentTower : IsScalarTower k k⟮X⟯ K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] K,
      IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K,
      ← IsScalarTower.algebraMap_apply k k[X] k⟮X⟯]

local instance momentTowerO : IsScalarTower k (inftyValuationSubring k) K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k⟮X⟯ K]
    rfl

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem tK_mul_polyX : tK k K * algebraMap k[X] K X = 1 := by
  rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K]
  exact tK_mul_XK k K

theorem scaled_poly_regular (r : k[X]) (d : ℕ) (hd : r.natDegree ≤ d) :
    tK k K ^ d * algebraMap k[X] K r ∈ Z := by
  have ht : tK k K ∈ Z := (Z).algebraMap_mem (tA k)
  rw [r.as_sum_range_C_mul_X_pow,map_sum,Finset.mul_sum]
  apply sum_mem
  intro i hi
  have hid : i ≤ d := by rw [Finset.mem_range] at hi; omega
  rw [map_mul,map_pow,mul_left_comm,← Nat.sub_add_cancel hid,pow_add,mul_assoc,
    ← mul_pow,tK_mul_polyX,one_pow,mul_one]
  change algebraMap k[X] K (algebraMap k k[X] _) * _ ∈ Z
  rw [← IsScalarTower.algebraMap_apply k k[X] K,
    IsScalarTower.algebraMap_apply k (inftyValuationSubring k) K]
  exact mul_mem ((Z).algebraMap_mem _) (pow_mem ht _)

variable [_root_.FunctionField k K]

theorem moment_injective (ℓ : Module.Dual k K)
    (hz : ∀ z : K, z ∈ Z → ℓ z = 0)
    (hm : ∀ z : K, z ∈ ringOfIntegers k K → ∀ j : ℕ, ℓ (tK k K ^ (j+1) * z) = 0) :
    ℓ = 0 := by
  ext z
  obtain ⟨m,hM⟩ := clear_infinity k K z
  obtain ⟨Q,hQ,hq⟩ := clear_finite k K z
  let n := Q.natDegree + m + 1
  let R := X ^ n % Q
  let T := X ^ n / Q
  let φ := algebraMap k[X] K
  let t := tK k K
  have hd : R.natDegree ≤ Q.natDegree :=
    natDegree_le_of_degree_le ((degree_mod_lt _ hQ).le.trans degree_le_natDegree)
  have hR : t ^ n * (φ R * z) ∈ Z := by
    have ht : t ∈ Z := (Z).algebraMap_mem (tA k)
    convert mul_mem (mul_mem (scaled_poly_regular k K R _ hd) hM) ht using 1
    unfold n φ t
    rw [pow_succ,pow_add]
    ring
  have hT : φ T * (φ Q * z) ∈ ringOfIntegers k K :=
    mul_mem ((ringOfIntegers k K).algebraMap_mem T) hq
  have he : t ^ n * (φ R * z) + t ^ n * (φ T * (φ Q * z)) = z := by
    calc
      _ = (t ^ n * φ (R + Q*T)) * z := by rw [map_add,map_mul]; ring
      _ = z := by
        rw [show R + Q*T = X^n from EuclideanDomain.mod_add_div _ _,map_pow,← mul_pow,
          show t * φ X = 1 from tK_mul_polyX k K, one_pow, one_mul]
  have hh : ℓ (t ^ n * (φ T * (φ Q * z))) = 0 := hm _ hT (Q.natDegree + m)
  exact Eq.trans (congrArg ℓ he.symm)
    ((map_add ℓ _ _).trans (by rw [hz _ hR,hh,zero_add]; rfl))

theorem independent_of_represents {ι : Type*} [Fintype ι]
    {ℓ : ι → Module.Dual k K} {h : ι → K}
    (hli : LinearIndependent k ℓ)
    (hz : ∀ i z, z ∈ Z → ℓ i z = 0)
    (hr : ∀ i, Represents k K (ℓ i) (h i)) : LinearIndependent k h := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  apply moment_injective k K
  · intro z hZ
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,hz _ z hZ,smul_zero,Finset.sum_const_zero]
  intro z hZ j
  choose p hp hp' using fun i => hr i z hZ
  let φ := IsScalarTower.toAlgHom k k[X] k⟮X⟯
  let T := (Algebra.trace k⟮X⟯ K).restrictScalars k
  have hv : φ (∑ i, c i • p i) = 0 := by
    calc
      _ = T ((∑ i, c i • h i) * z) := by
        rw [map_sum,Finset.sum_mul,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc, map_smul]
        exact congrArg (c i • ·) (hp i).symm
      _ = 0 := by rw [hc, zero_mul, map_zero]
  have hp0 : ∑ i, c i • p i = 0 :=
    IsFractionRing.injective k[X] k⟮X⟯ (hv.trans (map_zero φ).symm)
  have hc0 := congrArg (fun r : k[X] => r.coeff j) hp0
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,finsetSum_coeff,
    coeff_smul,hp',coeff_zero] using hc0

omit [_root_.FunctionField k K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] in
theorem trace_moment_bound {ℓ : Module.Dual k K} {h : K}
    (hz : ∀ z, z ∈ Z → ℓ z = 0) (hr : Represents k K ℓ h)
    {y : K} (hy : y ∈ ringOfIntegers k K) (hy' : tK k K * y ∈ Z) (i : ℕ) :
    ∃ p : k[X], Algebra.trace k⟮X⟯ K (h*y^i) = algebraMap k[X] k⟮X⟯ p ∧
      ∀ j, i ≤ j+1 → p.coeff j = 0 := by
  obtain ⟨p,hp,hj⟩ := hr _ (pow_mem hy i)
  refine ⟨p,hp,fun j hij => ?_⟩
  have ht : tK k K ∈ Z := (Z).algebraMap_mem (tA k)
  rw [hj]
  apply hz
  rw [← Nat.sub_add_cancel hij, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (pow_mem ht _) (pow_mem hy' _)

/-- An independent family of trace numerators of size g. The coefficient
of X^j in the i-th trace must vanish whenever j+1 ≥ i. -/
theorem trace_family [Algebra.IsSeparable k⟮X⟯ K] [IsFullConstantField k K]
    {y : K} (hy : y ∈ ringOfIntegers k K) (hy' : tK k K * y ∈ Z) :
    ∃ h : Fin (genus k K) → K, LinearIndependent k h ∧
      ∀ b, AtInfinity k K (h b) ∧ ∀ i : ℕ,
        ∃ p : k[X], Algebra.trace k⟮X⟯ K (h b * y^i) = algebraMap k[X] k⟮X⟯ p ∧
          ∀ j, i ≤ j+1 → p.coeff j = 0 := by
  obtain ⟨ℓ,hli,ha,hz⟩ := exists_functionals k K
  choose h hr hi using fun i => exists_representative k K (ℓ i) (ha i) (hz i)
  exact ⟨h,independent_of_represents k K hli hz hr,fun b =>
    ⟨hi b,trace_moment_bound k K (hz b) (hr b) hy hy'⟩⟩

end
end MO21003.InfinityLattice
#print axioms MO21003.InfinityLattice.moment_injective
#print axioms MO21003.InfinityLattice.independent_of_represents
#print axioms MO21003.InfinityLattice.trace_moment_bound
#print axioms MO21003.InfinityLattice.trace_family
