import RiemannRoch.RiemannRochTheorem.Basic
import RiemannRoch.Genus.Ramification
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Principal parts at infinity over the original constant field

This uses Guanghao Li's chart, integral closure at infinity and Riemann–Roch
at revision dbca5beed1da77e2ecd1eec207d0451fa57e8aa6.
-/
open scoped Polynomial RatFunc WithZero
open FunctionField FunctionField.Chart

noncomputable section
namespace MO21003.InfinityLattice

variable (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local notation "O" => inftyValuationSubring k
local notation "Z" => infiniteIntegers k K

local instance tower : IsScalarTower k k⟮X⟯ K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] K,
      IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K,
      ← IsScalarTower.algebraMap_apply k k[X] k⟮X⟯]

local instance towerO : IsScalarTower k O K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k⟮X⟯ K]
    rfl

abbrev regular : Submodule k K := (Z).toSubmodule.restrictScalars k

abbrev size := Module.finrank k⟮X⟯ K

def integralBasis : Module.Basis (Fin (size k K)) O Z :=
  Module.finBasisOfFinrankEq O Z (IsFractionRing.finrank_eq O k⟮X⟯ Z K).symm

def b (i : Fin (size k K)) : K := integralBasis k K i

omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem tK_mul_XK : tK k K * XK k K = 1 := (mul_comm ..).trans (XK_mul_tK k K)

omit [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem tK_mul {z : K} (hz : z ∈ regular k K) :
    tK k K * z ∈ regular k K :=
  (Z).mul_mem ((Z).algebraMap_mem (tA k)) hz

theorem constant_zero {a : k} (u : O) (he : algebraMap k O a = tA k * u) : a = 0 := by
  by_contra hn
  have hm : algebraMap k O a ∈ IsLocalRing.maximalIdeal O := by
    rw [maximalIdeal_infty_eq_span_t, Ideal.mem_span_singleton]
    exact ⟨u,he⟩
  exact hm ((isUnit_iff_ne_zero.mpr hn).map (algebraMap k O))

/-- The first principal parts of an integral basis are independent modulo Z. -/
theorem first_parts (c : Fin (size k K) → k)
    (hc : (∑ i, c i • (XK k K * b k K i)) ∈ regular k K) :
    ∀ i, c i = 0 := by
  classical
  let u : Z := ⟨_,hc⟩
  have he : (∑ i, algebraMap k O (c i) • integralBasis k K i) = tA k • u := by
    apply (show Function.Injective (Z).val from Subtype.val_injective)
    rw [map_sum, map_smul, Algebra.smul_def]
    change _ = tK k K * ∑ i, c i • (XK k K * b k K i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k O K,
      mul_smul_comm, ← mul_assoc, tK_mul_XK, one_mul, Algebra.smul_def]
    rfl
  intro i
  have hh := congrArg (fun a => (integralBasis k K).repr a i) he
  apply constant_zero k ((integralBasis k K).repr u i)
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using hh

def part (j : ℕ) (i : Fin (size k K)) : K := XK k K ^ (j+1) * b k K i

omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] in
theorem t_part (j : ℕ) (i : Fin (size k K)) :
    tK k K * part k K (j+1) i = part k K j i := by
  rw [part, pow_succ' _ (j+1), ← mul_assoc, ← mul_assoc, tK_mul_XK, one_mul, part]

omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] in
theorem t_part_zero (i : Fin (size k K)) :
    tK k K * part k K 0 i = b k K i := by
  rw [part, pow_one, ← mul_assoc, tK_mul_XK, one_mul]

theorem parts_zero (n : ℕ) (c : Fin n → Fin (size k K) → k)
    (h : (∑ j : Fin n, ∑ i, c j i • part k K j.val i) ∈ regular k K) :
    ∀ j i, c j i = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    have ht := tK_mul k K h
    simp only [Fin.val_zero, Fin.val_succ, mul_add, Finset.mul_sum,
      mul_smul_comm, t_part, t_part_zero] at ht
    have hlow : (∑ i, c 0 i • b k K i) ∈ regular k K :=
      (regular k K).sum_mem fun i _ => (regular k K).smul_mem _ (integralBasis k K i).property
    have htail := ih (fun j => c j.succ) (((regular k K).add_mem_iff_right hlow).mp ht)
    have hhead : ∀ i, c 0 i = 0 := by
      apply first_parts k K
      simpa only [htail, zero_smul, Finset.sum_const_zero, add_zero, Fin.val_zero, part, zero_add,
        pow_one] using h
    intro j
    exact Fin.cases hhead htail j

theorem independent (n : ℕ) :
    LinearIndependent k (fun ji : Fin n × Fin (size k K) =>
      (regular k K).mkQ (part k K ji.1.val ji.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ji
  rw [Fintype.sum_prod_type] at hc
  have hh : (∑ j : Fin n, ∑ i, c (j,i) • part k K j.val i) ∈ regular k K := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (regular k K).mkQ _ = 0
    simpa only [map_sum, map_smul] using hc
  exact parts_zero k K n (fun j i => c (j,i)) hh ji.1 ji.2

abbrev affine : Submodule k K := (ringOfIntegers k K).toSubmodule.restrictScalars k

abbrev bounded (n : ℕ) : Submodule k K :=
  (regular k K).comap (LinearMap.mul k K (tK k K ^ n))

abbrev poles (n : ℕ) : Submodule k K :=
  RRspace k K (n • polarDivisor k K (XK k K))

omit [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem regular_le_bounded (n : ℕ) : regular k K ≤ bounded k K n := by
  intro z hz
  change tK k K ^ n * z ∈ regular k K
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact tK_mul k K ih

theorem part_bounded (n : ℕ) (j : Fin n) (i : Fin (size k K)) :
    part k K j.val i ∈ bounded k K n := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j.val + 1 ≤ n from j.isLt)
  change tK k K ^ n * (XK k K ^ (j.val + 1) * b k K i) ∈ regular k K
  rw [congrArg (fun e : ℕ => tK k K ^ e) hm, Nat.add_comm (j.val + 1), pow_add,
    mul_assoc, ← mul_assoc _ _ (b k K i),
    ← mul_pow, tK_mul_XK, one_pow, one_mul]
  exact regular_le_bounded k K m (integralBasis k K i).property

theorem affine_bounded_le_poles (n : ℕ) :
    affine k K ⊓ bounded k K n ≤ poles k K n := by
  rintro z ⟨hz,ht⟩ v
  rcases v with v | v
  · have h : placeValuation k K (.inl v) z ≤ 1 :=
      v.valuation_le_one (K := K) (⟨z,hz⟩ : ringOfIntegers k K)
    have hn : 0 ≤ (n • polarDivisor k K (XK k K)) (.inl v) :=
      (nsmul_nonneg (polarDivisor_nonneg k K _) n) _
    exact h.trans (WithZero.exp_le_exp.mpr hn)
  · have ht' : placeValuation k K (.inr v) (tK k K ^ n * z) ≤ 1 :=
      v.valuation_le_one (K := K) (⟨tK k K ^ n * z,ht⟩ : Z)
    have hm := memRRspace_smul_polar k K (XK_ne_zero k K) n (.inr v)
    have he : (XK k K) ^ n * (tK k K ^ n * z) = z := by
      rw [← mul_assoc, ← mul_pow, XK_mul_tK, one_pow, one_mul]
    nth_rw 1 [← he]
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ht').trans hm

/-- Riemann–Roch gives the exact defect for a sufficiently large multiple
of the polar divisor of the chart variable. -/
theorem large_degree [IsFullConstantField k K] :
    ∃ n : ℕ, Module.finrank k (poles k K n) + genus k K = n * size k K + 1 := by
  obtain ⟨W,hW⟩ := exists_isCanonical k K
  let n := (deg k K W).toNat + 1
  have hd : deg k K (polarDivisor k K (XK k K)) = size k K :=
    le_antisymm (deg_polarX_le_finrank k K) (finrank_le_deg_polarX k K)
  have hp : 0 < size k K := Module.finrank_pos
  have hbig : deg k K W < (n : ℤ) * (size k K : ℤ) := by
    have h : (n : ℤ) * 1 ≤ (n : ℤ) * size k K :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (Int.natCast_nonneg _)
    unfold n at *
    omega
  let D := n • polarDivisor k K (XK k K)
  have hneg : deg k K (W-D) < 0 := by
    rw [deg_sub, show D = _ from rfl, deg_nsmul, hd]
    exact sub_neg.mpr hbig
  have h := riemann_roch k K hW D
  rw [RRspace_neg_deg_ell k K hneg] at h
  have he : deg k K D = (n : ℤ) * size k K := by rw [deg_nsmul, hd]
  rw [he, ← Nat.cast_mul] at h
  refine ⟨n,?_⟩
  change ell k K D + genus k K = n * size k K + 1
  omega

end MO21003.InfinityLattice

namespace MO21003.InfinityLattice

open Module

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

/-- A finite-dimensional subspace of a quotient gives at least its
dimension in independent forms annihilating the denominator. -/
theorem dual_on_quotient {F : Type*} [AddCommGroup F] [Module k F]
    (f : E →ₗ[k] F) (hf : Function.Surjective f) (W : Submodule k F)
    [FiniteDimensional k W] {m : ℕ} (hm : m ≤ finrank k W) :
    ∃ ℓ : Fin m → Module.Dual k E, LinearIndependent k ℓ ∧
      ∀ i x, f x = 0 → ℓ i x = 0 := by
  obtain ⟨g,hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have gs : Function.Surjective g :=
    fun w => ⟨W.subtype w, DFunLike.congr_fun hg w⟩
  let T := g.comp f
  have hs : Function.Surjective T := gs.comp hf
  let B := (Module.finBasis k W).dualBasis
  let e : Fin m → Fin (finrank k W) := Fin.castLE hm
  have he : Function.Injective e := Fin.castLE_injective hm
  refine ⟨T.dualMap ∘ B ∘ e, ?_, ?_⟩
  · exact (B.linearIndependent.comp e he).map' _
      (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hs))
  · intro i x hx
    change B (e i) (g (f x)) = 0
    rw [hx, map_zero, map_zero]

/-- Count a space of principal parts modulo functions regular away from
infinity. The common constants remove one dimension from the possible
kernel. No finiteness hypothesis on the full quotient is needed. -/
theorem functionals_of_parts (R Z U L : Submodule k E)
    (hZU : Z ≤ U) (hRL : R ⊓ U ≤ L) (ha : ∃ a : E, a ≠ 0 ∧ a ∈ Z ∧ a ∈ L)
    [FiniteDimensional k L] {I : Type*} [Fintype I] (u : I → E)
    (hu : ∀ i, u i ∈ U) (hi : LinearIndependent k (Z.mkQ ∘ u))
    {m : ℕ} (hm : finrank k L + m = Fintype.card I + 1) :
    ∃ ℓ : Fin m → Module.Dual k E, LinearIndependent k ℓ ∧
      (∀ i x, x ∈ R → ℓ i x = 0) ∧ (∀ i x, x ∈ Z → ℓ i x = 0) := by
  let P := Submodule.span k (Set.range (Z.mkQ ∘ u))
  have : FiniteDimensional k P := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hP : P ≤ U.map Z.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,hu i,rfl⟩
  have hrank : finrank k P = Fintype.card I := finrank_span_eq_card hi
  let S := R.map Z.mkQ
  let q := S.mkQ.comp P.subtype
  let l := Z.mkQ.comp L.subtype
  have hsub (z : q.ker) : z.val.val ∈ l.range := by
    have hz : z.val.val ∈ S :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp z.property)
    obtain ⟨r,hr,he⟩ := hz
    obtain ⟨a,ha,he'⟩ := hP z.val.property
    have hdiff : r-a ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Z.mkQ (r-a) = 0
      rw [map_sub, he, he', sub_self]
    have hU : r ∈ U := by simpa using U.add_mem (hZU hdiff) ha
    exact ⟨⟨r,hRL ⟨hr,hU⟩⟩,he⟩
  let i : q.ker →ₗ[k] l.range := (P.subtype.comp q.ker.subtype).codRestrict l.range hsub
  have hi' : Function.Injective i := by
    intro y z he
    exact Subtype.ext (Subtype.ext (congrArg (fun r : l.range => r.val) he))
  have hk := LinearMap.finrank_le_finrank_of_injective hi'
  have hpos : 0 < finrank k l.ker := by
    obtain ⟨a,ha,haz,hal⟩ := ha
    apply finrank_pos_iff_exists_ne_zero.mpr
    have ha' : (⟨a,hal⟩ : L) ∈ l.ker := by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).mpr haz
    exact ⟨⟨_,ha'⟩, fun e => ha (congrArg (fun z : l.ker => z.val.val) e)⟩
  have hq : m ≤ finrank k q.range := by
    have hl := l.finrank_range_add_finrank_ker
    have hq := q.finrank_range_add_finrank_ker
    omega
  let f := S.mkQ.comp Z.mkQ
  obtain ⟨ℓ,hℓ,hzero⟩ := dual_on_quotient f (S.mkQ_surjective.comp Z.mkQ_surjective) q.range hq
  refine ⟨ℓ,hℓ,?_,?_⟩
  · intro j x hx
    exact hzero j x ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x,hx,rfl⟩)
  · intro j x hx
    apply hzero
    have he : Z.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [show f = S.mkQ.comp Z.mkQ from rfl, LinearMap.comp_apply, he, map_zero]

end MO21003.InfinityLattice

namespace MO21003.InfinityLattice

variable (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
    [IsFullConstantField k K]

/-- For every function field in Li's separable chart there are at least
g independent k-linear functionals killing the entire finite and infinite
integral closures. In particular they kill k[x,y] for every y integral
over the chart polynomial ring k[x]. -/
theorem exists_functionals :
    ∃ ℓ : Fin (genus k K) → Module.Dual k K, LinearIndependent k ℓ ∧
      (∀ i x, x ∈ ringOfIntegers k K → ℓ i x = 0) ∧
      (∀ i x, x ∈ infiniteIntegers k K → ℓ i x = 0) := by
  obtain ⟨n,hn⟩ := large_degree k K
  have hz : (1 : K) ∈ regular k K := (infiniteIntegers k K).one_mem
  have h₁ : (1 : K) ∈ poles k K n :=
    affine_bounded_le_poles k K n
      ⟨(ringOfIntegers k K).one_mem, regular_le_bounded k K n hz⟩
  exact functionals_of_parts (affine k K) (regular k K) (bounded k K n) (poles k K n)
    (regular_le_bounded k K n) (affine_bounded_le_poles k K n) ⟨1,one_ne_zero,hz,h₁⟩
    (fun ji : Fin n × Fin (size k K) => part k K ji.1.val ji.2)
    (fun ji => part_bounded k K n ji.1 ji.2) (independent k K n)
    (by simpa using hn)

end MO21003.InfinityLattice
#print axioms MO21003.InfinityLattice.first_parts
#print axioms MO21003.InfinityLattice.independent
#print axioms MO21003.InfinityLattice.affine_bounded_le_poles
#print axioms MO21003.InfinityLattice.large_degree
#print axioms MO21003.InfinityLattice.dual_on_quotient
#print axioms MO21003.InfinityLattice.exists_functionals
