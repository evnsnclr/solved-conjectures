import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions

/-!
# A uniqueness lemma for two lifts of a function ring

Let x be a parameter for the function field K/k. A difference of lifts
of a subalgebra R into a K-algebra that satisfies the Leibniz rule for
the inclusion R → K and vanishes at x must vanish on all of R.
We descend the polynomial degree over k[x], so denominators never occur
in the derivative calculation.
-/

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial
open Polynomial

namespace MO21003

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)

private theorem algebraic_over_parameter (x : R) (halg : Algebra.IsAlgebraic k⟮(x : K)⟯ K)
    (y : R) : IsAlgebraic (Algebra.adjoin k {x}) y := by
  have h : IsAlgebraic (Algebra.adjoin k {R.val x}) (R.val y) :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {R.val x}) k⟮R.val x⟯ K).mpr
      (halg.1 (R.val y))
  let e := ((Algebra.adjoin k {x}).equivMapOfInjective R.val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (R.val.map_adjoin_singleton x))
  exact (isAlgebraic_ringHom_iff_of_comp_eq e R.val Subtype.val_injective rfl).mp h

private theorem has_simple_relation {S T : Type*} [CommRing S] [IsDomain S] [CharZero S]
    [CommRing T] [Algebra S T] (hinj : Function.Injective (algebraMap S T))
    (y : T) (hy : IsAlgebraic S y) :
    ∃ p : S[X], aeval y p = 0 ∧ aeval y p.derivative ≠ 0 := by
  obtain ⟨p,hp,h0⟩ := hy
  suffices ∀ q : S[X], q ≠ 0 → aeval y q = 0 →
      ∃ f : S[X], aeval y f = 0 ∧ aeval y f.derivative ≠ 0 from this p hp h0
  intro q
  induction q using WellFounded.induction (measure (fun q : S[X] => q.natDegree)).wf with
  | h q ih =>
    intro hq hqy
    by_cases hder : aeval y q.derivative = 0
    · have hdeg : q.natDegree ≠ 0 := by
        intro hz
        have he := eq_C_of_natDegree_eq_zero hz
        rw [he, aeval_C] at hqy
        have hco : q.coeff 0 = 0 := hinj (hqy.trans (map_zero _).symm)
        exact hq (he.trans (by rw [hco, map_zero]))
      exact ih _ (natDegree_derivative_lt hdeg) (derivative_ne_zero.mpr hdeg) hder
    exact ⟨q,hqy,hder⟩

variable [CharZero K] {A : Type*} [CommRing A] [Algebra K A] [Algebra k A]

set_option synthInstance.maxHeartbeats 80000 in
/-- Two lifts that agree at x agree on R if their difference satisfies
the Leibniz rule for the inclusion R → K. -/
theorem equal_lifts_of_leibniz (x : R) (halg : Algebra.IsAlgebraic k⟮(x : K)⟯ K)
    (ψ χ : R →ₐ[k] A) (hx : ψ x = χ x)
    (hmul : ∀ u v : R, ψ (u*v) - χ (u*v) =
      (u : K) • (ψ v - χ v) + (v : K) • (ψ u - χ u)) :
    ψ = χ := by
  let S := Algebra.adjoin k {x}
  have he : Set.EqOn ψ χ S := AlgHom.eqOn_adjoin_iff.mpr (by
    rintro _ (rfl : _ = x)
    exact hx)
  ext y
  obtain ⟨p,h0,hd⟩ := has_simple_relation (S := S) (T := R) Subtype.val_injective y
    (algebraic_over_parameter R x halg y)
  have hdiff (q : S[X]) : ψ (aeval y q) - χ (aeval y q) =
      ((aeval y q.derivative : R) : K) • (ψ y - χ y) := by
    induction q using Polynomial.recOnHorner with
    | M0 => simp
    | MC q a _ _ ih =>
      have ha : ψ (algebraMap S R a) = χ (algebraMap S R a) := he a.property
      rw [map_add, map_add, map_add, aeval_C, ha, add_sub_add_right_eq_sub,
        map_add, derivative_C, add_zero, ih]
    | MX q _ ih =>
      rw [map_mul, aeval_X, hmul, ih, derivative_mul, derivative_X, mul_one, map_add,
        map_mul, aeval_X, Subalgebra.coe_add, Subalgebra.coe_mul, add_smul, mul_smul,
        smul_comm, add_comm]
  have h := hdiff p
  rw [h0, map_zero, map_zero, sub_self] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_left (Subtype.val_injective.ne hd))

end MO21003

#print axioms MO21003.equal_lifts_of_leibniz
