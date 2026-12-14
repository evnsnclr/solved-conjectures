import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Truncated Taylor maps for a differential field

The iterated product rule follows the antidiagonal proof in Frédéric
Marbach's `LieDerivation.iterate_apply_lie` (Mathlib, Apache 2.0).
The Taylor sum is evaluated directly at a nilpotent element. This handles
the universal variable in K[T]/(T^s) and its later specializations.
-/

noncomputable section

open scoped TensorProduct Polynomial
open Finset
namespace MO21003

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (D : Derivation k K K)

private theorem iterate_mul (n : ℕ) (x y : K) :
    D^[n] (x*y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 •
      (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := K)
      (fun i j => D^[i] x * D^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, D.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, mul_comm]

private theorem sum_quot {ι : Type*} (s : Finset ι) (g : ι → K) (x : K) :
    (∑ i ∈ s, g i) / x = ∑ i ∈ s, g i / x := by
  simp only [div_eq_mul_inv, sum_mul]

variable [CharZero K]

private theorem divided_mul (n : ℕ) (x y : K) :
    D^[n] (x*y) / (n.factorial : K) =
      ∑ i ∈ range (n+1), (D^[i] x / (i.factorial : K)) *
        (D^[n-i] y / ((n-i).factorial : K)) := by
  rw [iterate_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_quot]
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (n.choose i : K) * i.factorial * (n-i).factorial = n.factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hle]
  rw [nsmul_eq_mul, div_mul_div_comm, div_eq_div_iff
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))), ← he]
  ring

variable {A : Type*} [CommRing A] [Algebra K A] {s : ℕ}

private def tay (s : ℕ) (t : A) (x : K) : A :=
  ∑ i ∈ range s, algebraMap K A (D^[i] x / (i.factorial : K)) * t^i

private theorem tay_mul (t : A) (ht : t^s = 0) (x y : K) :
    tay D s t (x*y) = tay D s t x * tay D s t y := by
  let p (z : K) (i : ℕ) := algebraMap K A (D^[i] z / (i.factorial : K)) * t^i
  have hterm (n : ℕ) : p (x*y) n =
      ∑ i ∈ range (n+1), p x i * p y (n-i) := by
    unfold p
    rw [divided_mul, map_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul, mul_mul_mul_comm (algebraMap K A _) (t^i), ← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  change (∑ i ∈ range s, p (x*y) i) = (∑ i ∈ range s, p x i) * (∑ i ∈ range s, p y i)
  simp_rw [hterm]
  rw [sum_range_diag_flip s (fun i j => p x i * p y j), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_subset (range_mono (Nat.sub_le s i)) fun j _ hj => ?_
  have hle : s ≤ i+j := by simp only [mem_range] at hj; omega
  unfold p
  rw [mul_mul_mul_comm, ← pow_add, pow_eq_zero_of_le hle ht, mul_zero]

omit [CharZero K] in
private theorem tay_const (t : A) (ht : t^s = 0) (x : K) (hx : D x = 0) :
    tay D s t x = algebraMap K A x := by
  unfold tay
  cases s with
  | zero =>
    rw [pow_zero] at ht
    simp only [range_zero, sum_empty]
    exact (mul_one (algebraMap K A x) ▸ show (0:A) = algebraMap K A x * 1 by rw [ht,mul_zero])
  | succ n =>
    rw [sum_range_succ']
    have hz (i : ℕ) : D^[i+1] x = 0 := by
      rw [Function.iterate_succ_apply, hx]
      exact Function.iterate_fixed (map_zero D) i
    simp [hz]

variable [Algebra k A] [IsScalarTower k K A]

/-- The Taylor homomorphism evaluated at any element annihilated by the s-th power. -/
def taylorAt (t : A) (ht : t^s = 0) : K →ₐ[k] A where
  toFun := tay D s t
  map_zero' := (tay_const D t ht 0 (map_zero D)).trans (map_zero _)
  map_one' := (tay_const D t ht 1 D.map_one_eq_zero).trans (map_one _)
  map_mul' := tay_mul D t ht
  map_add' := by
    intro x y
    have hadd (i : ℕ) : D^[i] (x+y) = D^[i] x + D^[i] y := by
      induction i with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_add,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [tay, hadd, add_div, map_add, add_mul, sum_add_distrib]
  commutes' r := (tay_const D t ht _ (D.map_algebraMap r)).trans
    (IsScalarTower.algebraMap_apply k K A r).symm

theorem taylorAt_apply (t : A) (ht : t^s = 0) (x : K) :
    taylorAt D t ht x = ∑ i ∈ range s, algebraMap K A (D^[i] x / (i.factorial : K)) * t^i :=
  rfl

theorem taylorAt_parameter (t : A) (ht : t^s = 0) (x : K) (hx : D x = 1) :
    taylorAt D t ht x = algebraMap K A x + t := by
  have hz (i : ℕ) : D^[i+1+1] x = 0 := by
    rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero]
    exact Function.iterate_fixed (map_zero D) i
  have h : tay D (s+2) t x = algebraMap K A x + t := by
    unfold tay
    rw [sum_range_succ', sum_range_succ']
    simp [hz, hx]
    exact add_comm _ _
  unfold tay at h
  rw [sum_range_succ, sum_range_succ, pow_succ t s, ht, zero_mul, mul_zero, mul_zero,
    add_zero, add_zero] at h
  exact h

section Jet

variable (K)

/-- Universal truncated Taylor target. -/
abbrev Jet (s : ℕ) := AdjoinRoot (Polynomial.X ^ s : K[X])

/-- The nilpotent parameter in the Taylor target. -/
def jetX (s : ℕ) : Jet K s := AdjoinRoot.root _

omit [CharZero K] in
theorem jetX_pow (s : ℕ) : jetX K s ^ s = 0 := by
  change (AdjoinRoot.mk (Polynomial.X^s : K[X]) Polynomial.X)^s = 0
  rw [← map_pow, AdjoinRoot.mk_self]

omit [CharZero K] in
theorem jet_finrank (s : ℕ) : Module.finrank K (Jet K s) = s := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow s)),
    Fintype.card_fin, Polynomial.natDegree_X_pow]

omit [CharZero K] in
theorem jet_finite (s : ℕ) : FiniteDimensional K (Jet K s) :=
  (Polynomial.monic_X_pow s).finite_adjoinRoot

end Jet

variable (R : Subalgebra k K)

/-- Taylor expansion on the right side, K-linear on the left side. -/
def taylorJet (s : ℕ) : K ⊗[k] R →ₐ[K] Jet K s :=
  (AlgHom.liftEquiv k K R (Jet K s)) ((taylorAt D _ (jetX_pow K s)).comp R.val)

theorem taylorJet_tmul (s : ℕ) (a : K) (z : R) :
    taylorJet D R s (a ⊗ₜ[k] z) = a • taylorAt D _ (jetX_pow K s) (z : K) := rfl

theorem taylorJet_parameter (s : ℕ) (x : R) (hx : D (x : K) = 1) :
    taylorJet D R s (1 ⊗ₜ[k] x - (x : K) ⊗ₜ[k] (1 : R)) = jetX K s := by
  rw [map_sub, taylorJet_tmul, taylorJet_tmul, one_smul, taylorAt_parameter D _ _ _ hx,
    Subalgebra.coe_one, map_one, Algebra.smul_def, mul_one, add_sub_cancel_left]

theorem taylorJet_surjective (s : ℕ) (x : R) (hx : D (x : K) = 1) :
    Function.Surjective (taylorJet D R s) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff,
    Set.singleton_subset_iff]
  exact ⟨_, taylorJet_parameter D R s x hx⟩

section Equation

variable {ι : Type*} [Fintype ι] (a : ι → K)

theorem taylorAt_combination (z : ι → K) (t : A) (ht : t^s = 0) :
    ∑ i, algebraMap K A (a i) * taylorAt D t ht (z i) =
      ∑ j ∈ range s, algebraMap K A ((∑ i, a i * D^[j] (z i)) / (j.factorial : K)) * t^j := by
  simp only [taylorAt_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_quot, map_sum, sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_div_assoc, map_mul, mul_assoc]

/-- The equation supplied by the Wronskian has exact order s. -/
theorem taylorAt_last (z : ι → K)
    (hrow : ∀ j : ℕ, j < s → ∑ i, a i * D^[j] (z i) = 0)
    (hlast : ∑ i, a i * D^[s] (z i) = (s.factorial : K)) (t : A) (ht : t^(s+1) = 0) :
    ∑ i, algebraMap K A (a i) * taylorAt D t ht (z i) = t^s := by
  rw [taylorAt_combination, sum_range_succ, hlast,
    div_self (Nat.cast_ne_zero.mpr s.factorial_ne_zero), map_one, one_mul]
  refine add_eq_right.mpr (sum_eq_zero fun j hj => ?_)
  rw [hrow j (mem_range.mp hj), zero_div, map_zero, zero_mul]

theorem taylorJet_zero (z : ι → R)
    (hrow : ∀ j : ℕ, j < s → ∑ i, a i * D^[j] (z i : K) = 0) :
    taylorJet D R s (∑ i, a i ⊗ₜ[k] z i) = 0 := by
  simp only [map_sum, taylorJet_tmul, Algebra.smul_def]
  rw [taylorAt_combination]
  refine sum_eq_zero fun j hj => ?_
  rw [hrow j (mem_range.mp hj), zero_div, map_zero, zero_mul]

theorem taylorJet_last (z : ι → R)
    (hrow : ∀ j : ℕ, j < s → ∑ i, a i * D^[j] (z i : K) = 0)
    (hlast : ∑ i, a i * D^[s] (z i : K) = (s.factorial : K)) :
    taylorJet D R (s+1) (∑ i, a i ⊗ₜ[k] z i) = jetX K (s+1) ^ s := by
  simp only [map_sum, taylorJet_tmul, Algebra.smul_def]
  exact taylorAt_last D a (fun i => (z i : K)) hrow hlast _ _

end Equation

section Specialize

/-- Send the jet variable to an element annihilated by the same power. -/
def jetEval (t : A) (ht : t^s = 0) : Jet K s →ₐ[K] A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K A) t (by rw [Polynomial.eval₂_pow,
    Polynomial.eval₂_X, ht])

omit [CharZero K] in
theorem jetEval_jetX (t : A) (ht : t^s = 0) : jetEval (K := K) t ht (jetX K s) = t :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation commutes with any K-algebra homomorphism, including a map
to a shorter truncation whenever the new nilpotence bound is smaller. -/
theorem taylorAt_map {B : Type*} [CommRing B] [Algebra K B] [Algebra k B]
    [IsScalarTower k K B] (f : A →ₐ[K] B) (t : A) (ht : t^s = 0)
    {m : ℕ} (hm : m ≤ s) (hu : (f t)^m = 0) (x : K) :
    f (taylorAt D t ht x) = taylorAt D (f t) hu x := by
  simp only [taylorAt_apply, map_sum, map_mul, AlgHom.commutes, map_pow]
  symm
  refine sum_subset (range_mono hm) fun j _ hj => ?_
  rw [pow_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hj)) hu, mul_zero]

theorem jetEval_taylorJet (t : A) (ht : t^s = 0) (a : K) (z : R) :
    jetEval t ht (taylorJet D R s (a ⊗ₜ[k] z)) = a • taylorAt D t ht (z : K) := by
  rw [taylorJet_tmul, map_smul]
  simp only [taylorAt_apply, map_sum, map_mul, AlgHom.commutes, map_pow, jetEval_jetX]

theorem taylorAt_zero (hs : 0 < s) (x : K) :
    taylorAt D (0 : A) (zero_pow hs.ne') x = algebraMap K A x := by
  rw [taylorAt_apply, sum_eq_single_of_mem 0 (mem_range.mpr hs)]
  · simp
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

end Specialize

end MO21003

#print axioms MO21003.taylorJet_surjective
#print axioms MO21003.jet_finrank
#print axioms MO21003.taylorJet_zero
#print axioms MO21003.taylorJet_last
#print axioms MO21003.taylorAt_map
