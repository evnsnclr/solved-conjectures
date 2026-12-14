/-
This file uses OpenAI's exponential-discrepancy residue lemma as adapted
in AxResidue. The extra coordinate is a prescribed multiplicative
combination. Its nonzero order tests an arbitrary integer row.
-/
module

public import AxDescent
public import Mathlib.RingTheory.Algebraic.Defs
import AxResidue
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
open TarskiAxSupport.Schanuel
namespace TarskiAx

variable {ι K : Type} [Field K] [CharZero K] [Fintype ι]

/-- Preserve the integral relations among the entries of a nonzero row
while replacing its coefficients by integers. Choose a rational linear
functional nonzero on one entry, then clear the finitely many denominators. -/
theorem integerRow (c : ι → K) (hc : c ≠ 0) :
    ∃ n : ι → ℤ, n ≠ 0 ∧
      ∀ m : ι → ℤ, c ⬝ᵥ (fun i => (m i : K)) = 0 →
        (fun i => (n i : K)) ⬝ᵥ (fun i => (m i : K)) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hh : ¬ ∀ p : Module.Dual ℚ K, p (c i) = 0 :=
    fun h => hi ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  obtain ⟨p,hp⟩ := not_forall.mp hh
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ)
    (fun j => p (c j))
  have hq (j) : ∃ n : ℤ, (n : ℚ) = ((a : ℤ) : ℚ) * p (c j) := by
    obtain ⟨n, hn⟩ := ha j
    refine ⟨n, ?_⟩
    change (n : ℚ) = (a : ℤ) • p (c j) at hn
    rwa [zsmul_eq_mul] at hn
  choose n hn using hq
  refine ⟨n, ?_, ?_⟩
  · have hpos : 0 < (a : ℤ) := a.2
    intro hzero
    have hne : (n i : ℚ) ≠ 0 := by
      rw [hn]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') hp
    exact hne (by simp [hzero])
  · intro m hm
    have hr : ∑ j, p (c j) * (m j : ℚ) = 0 := by
      have hh := congrArg p hm
      simp only [dotProduct, map_sum, map_zero] at hh
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hh
      rw [mul_comm, ← zsmul_eq_mul, mul_comm, ← zsmul_eq_mul, map_zsmul]
    have hz : ∑ j, n j * m j = 0 := by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_sum, Int.cast_mul, hn, mul_assoc, ← Finset.mul_sum, hr, mul_zero,
        Int.cast_zero]
    simpa only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] using
      congrArg (Int.cast : ℤ → K) hz

omit [Fintype ι] in
/-- The logarithmic derivative of a finite product of integral powers. -/
theorem log_prod (D : Derivation ℚ K K) (y : ι → K) (hy : ∀ i, y i ≠ 0)
    (n : ι → ℤ) (s : Finset ι) :
    D (∏ i ∈ s, y i ^ n i) / (∏ i ∈ s, y i ^ n i) =
      ∑ i ∈ s, (n i : K) * (D (y i) / y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : ∏ j ∈ s, y j ^ n j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy j)
    have h2 : y i ^ n i ≠ 0 := zpow_ne_zero _ (hy i)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ← ih, D.leibniz, smul_eq_mul,
      smul_eq_mul, D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ (hy i), zpow_one]
    have h3 := hy i
    field_simp
    ring

/-- Add a product coordinate to the exponential pair. Its discrepancy is
the prescribed integral combination of the original discrepancies. -/
theorem disc_prod (E : Derivation ℚ K K) (x y : ι → K) (hy : ∀ i, y i ≠ 0)
    (n : ι → ℤ) :
    E (∑ i, (n i : K) * x i) - E (∏ i, y i ^ n i) / (∏ i, y i ^ n i) =
      (fun i => (n i : K)) ⬝ᵥ disc y x E := by
  rw [map_sum, log_prod E y hy n]
  simp only [dotProduct, disc_apply, mul_sub, Finset.sum_sub_distrib, E.leibniz,
    E.map_intCast, mul_zero, add_zero, smul_eq_mul]

/-- An integral test that detects the prescribed row. For any relation
over L, the residue at the added coordinate also annihilates that relation. -/
theorem integralTest (L : IntermediateField ℚ K) (x y : ι → K)
    (hy : ∀ i, y i ≠ 0) (n : ι → ℤ)
    (hn : Transcendental L (∏ i, y i ^ n i)) :
    ∃ m : ι → ℤ, (fun i => (n i : K)) ⬝ᵥ (fun i => (m i : K)) ≠ 0 ∧
      ∀ c : ι → K, (∀ i, c i ∈ L) → Annihilates L x y c →
        c ⬝ᵥ (fun i => (m i : K)) = 0 := by
  let Y : Option ι → K := fun a => a.elim (∏ i, y i ^ n i) y
  let X : Option ι → K := fun a => a.elim (∑ i, (n i : K) * x i) x
  obtain ⟨u,hu,_,h⟩ := Ax.residue L Y X none hn
  refine ⟨fun i => u (some i), ?_, ?_⟩
  · let b : Option ι → K := fun a => a.elim (-1) (fun i => (n i : K))
    have hv : ∀ a, b a ∈ L := by
      rintro (_ | i)
      · exact L.neg_mem L.one_mem
      · exact L.intCast_mem (n i)
    have ht := h b hv (by
      intro E _
      rw [dotProduct, Fintype.sum_option]
      change (-1) * (E (∑ i, (n i : K) * x i) -
          E (∏ i, y i ^ n i) / (∏ i, y i ^ n i)) +
        ((fun i => (n i : K)) ⬝ᵥ disc y x E) = 0
      rw [disc_prod E x y hy n, neg_one_mul, neg_add_cancel])
    rw [dotProduct, Fintype.sum_option] at ht
    change (-1) * (u none : K) + ((fun i => (n i : K)) ⬝ᵥ
      (fun i => (u (some i) : K))) = 0 at ht
    intro hz
    rw [hz, add_zero, neg_one_mul, neg_eq_zero] at ht
    exact hu (Int.cast_eq_zero.mp ht)
  · intro c hc hr
    let b : Option ι → K := fun a => a.elim 0 c
    have hv : ∀ a, b a ∈ L := by
      rintro (_ | i)
      · exact L.zero_mem
      · exact hc i
    have ht := h b hv (by
      intro E hE
      rw [dotProduct, Fintype.sum_option]
      change 0 * _ + c ⬝ᵥ disc y x E = 0
      rw [zero_mul, zero_add, hr E hE])
    rw [dotProduct, Fintype.sum_option] at ht
    change 0 * _ + c ⬝ᵥ (fun i => (u (some i) : K)) = 0 at ht
    rwa [zero_mul, zero_add] at ht

end TarskiAx
