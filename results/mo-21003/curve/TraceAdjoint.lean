import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Trace.Basic

/-!
# Recovering adjoint values from the trace moments

For an arbitrary polynomial q vanishing on a primitive generator y, an
explicit polynomial B in the trace moments of h recovers h q'(y). At
every root r of q over an algebraically closed extension, either no
embedding sends y to r and B(r) = 0, or one does and B(r) = σ(h) q'(r).
There is no irreducibility or simple-root hypothesis on q.
-/
open Polynomial
noncomputable section
namespace MO21003

/-- The adjoint obtained from the coefficient sequence of trace moments. -/
def traceAdjoint {A : Type*} [CommSemiring A] (q : A[X]) (p : ℕ → A) : A[X] :=
  ∑ j ∈ q.support, C (q.coeff j) * ∑ i ∈ Finset.range j, X ^ (j-1-i) * C (p i)

theorem traceAdjoint_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (hf : Function.Injective f) (q : A[X]) (p : ℕ → A) :
    (traceAdjoint q p).map f = traceAdjoint (q.map f) (f ∘ p) := by
  simp only [traceAdjoint, support_map_of_injective q hf, coeff_map, Function.comp_apply,
    Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

variable {A K L : Type*} [Field A] [Field K] [Field L] [Algebra A K] [Algebra A L]

namespace TraceAdjoint

def kernel (q : A[X]) (r u : L) : L :=
  ∑ j ∈ q.support, algebraMap A L (q.coeff j) *
    ∑ i ∈ Finset.range j, r ^ (j-1-i) * u ^ i

theorem kernel_mul (q : A[X]) (r u : L) :
    kernel q r u * (u-r) = aeval u q - aeval r q := by
  rw [kernel, Finset.sum_mul, aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum,
    Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ← mul_sub]
  apply congrArg ((algebraMap A L (q.coeff j)) * ·)
  refine Eq.trans ?_ ((Commute.all u r).geom_sum₂_mul j)
  apply congrArg (· * (u-r))
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem kernel_self (q : A[X]) (r : L) : kernel q r r = aeval r q.derivative := by
  rw [kernel, derivative_apply, Polynomial.sum, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ i ∈ Finset.range j, r ^ (j-1-i) * r ^ i) =
      ∑ _i ∈ Finset.range j, r ^ (j-1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← pow_add, Nat.sub_add_cancel (by exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, _root_.map_mul,
    aeval_C, _root_.map_mul, map_natCast, _root_.map_pow, aeval_X, mul_assoc]

theorem kernel_zero {q : A[X]} {r u : L} (hr : aeval r q = 0) (hu : aeval u q = 0)
    (hne : u ≠ r) : kernel q r u = 0 := by
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
  rw [kernel_mul, hr, hu, sub_zero]

theorem embedding_ext {y : K} (hy : IntermediateField.adjoin A {y} = ⊤)
    {σ τ : K →ₐ[A] L} (he : σ y = τ y) : σ = τ := by
  have hh : σ.comp (⊤ : IntermediateField A K).val =
      τ.comp (⊤ : IntermediateField A K).val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin A hy.symm
    rintro z (h : z ∈ ({y} : Set K))
    obtain rfl := Set.mem_singleton_iff.mp h
    exact he
  exact AlgHom.ext fun z => DFunLike.congr_fun hh ⟨z,by trivial⟩

variable [FiniteDimensional A K] [Algebra.IsSeparable A K] [IsAlgClosed L]

theorem eval_sum (q : A[X]) (h y : K) (r : L) :
    aeval r (traceAdjoint q (fun i => Algebra.trace A K (h*y^i))) =
      ∑ σ : K →ₐ[A] L, σ h * kernel q r (σ y) := by
  calc
    _ = ∑ j ∈ q.support, ∑ i ∈ Finset.range j, ∑ σ : K →ₐ[A] L,
        algebraMap A L (q.coeff j) * (r ^ (j-1-i) * (σ h * σ y ^ i)) := by
      simp only [traceAdjoint, _root_.map_sum, _root_.map_mul, aeval_C, _root_.map_pow,
        aeval_X, trace_eq_sum_embeddings, Finset.mul_sum]
    _ = ∑ j ∈ q.support, ∑ σ : K →ₐ[A] L, ∑ i ∈ Finset.range j,
        algebraMap A L (q.coeff j) * (r ^ (j-1-i) * (σ h * σ y ^ i)) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [kernel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl

theorem at_embedding {q : A[X]} {y : K} (h : K) (hy : aeval y q = 0)
    (hgen : IntermediateField.adjoin A {y} = ⊤) (σ : K →ₐ[A] L) :
    aeval (σ y) (traceAdjoint q (fun i => Algebra.trace A K (h*y^i))) =
      σ h * aeval (σ y) q.derivative := by
  have hσ (τ : K →ₐ[A] L) : aeval (τ y) q = 0 := by rw [aeval_algHom_apply,hy,map_zero]
  rw [eval_sum, Finset.sum_eq_single σ]
  · rw [kernel_self]
  · intro τ _ hτ
    rw [kernel_zero (hσ σ) (hσ τ) (mt (embedding_ext hgen) hτ), mul_zero]
  · simp

theorem at_root {q : A[X]} {y : K} (h : K) (hy : aeval y q = 0)
    (hgen : IntermediateField.adjoin A {y} = ⊤) {r : L} (hr : aeval r q = 0) :
    aeval r (traceAdjoint q (fun i => Algebra.trace A K (h*y^i))) = 0 ∨
    ∃ σ : K →ₐ[A] L, σ y = r ∧
      aeval r (traceAdjoint q (fun i => Algebra.trace A K (h*y^i))) =
        σ h * aeval r q.derivative := by
  by_cases he : ∃ σ : K →ₐ[A] L, σ y = r
  · obtain ⟨σ,rfl⟩ := he
    exact Or.inr ⟨σ,rfl,at_embedding h hy hgen σ⟩
  left
  rw [eval_sum]
  apply Finset.sum_eq_zero
  intro σ _
  have hσ : aeval (σ y) q = 0 := by rw [aeval_algHom_apply,hy,map_zero]
  rw [kernel_zero hr hσ (fun e => he ⟨σ,e⟩), mul_zero]

theorem at_generator {q : A[X]} {y : K} (h : K) (hy : aeval y q = 0)
    (hgen : IntermediateField.adjoin A {y} = ⊤) :
    aeval y (traceAdjoint q (fun i => Algebra.trace A K (h*y^i))) =
      h * aeval y q.derivative := by
  let σ := IsScalarTower.toAlgHom A K (AlgebraicClosure K)
  apply (show Function.Injective σ from σ.injective)
  rw [← aeval_algHom_apply σ, _root_.map_mul σ, ← aeval_algHom_apply σ]
  exact at_embedding h hy hgen σ

end TraceAdjoint
end MO21003

#print axioms MO21003.traceAdjoint_map
#print axioms MO21003.TraceAdjoint.at_root
#print axioms MO21003.TraceAdjoint.at_generator
