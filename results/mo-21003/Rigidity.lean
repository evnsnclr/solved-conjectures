import Descent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Bases.Basic

/-!
# Rigidity over the generic point of the rational plane

Restrict rational functions to rational points where their denominators
are nonzero. The corresponding germs form a ring. Equality in this ring
means equality on the complement of a proper algebraic set. Embedding the
function field into it transfers injectivity from rational points.

This is the elementary obstruction used in the two low-genus cases of
Geometry.md. The construction of a second point on the generic fibre is
a separate geometric step.
-/

open Filter MvPolynomial
open scoped nonZeroDivisors
noncomputable section

namespace MO21003

abbrev PlaneField := FractionRing Binary

private theorem planeBasis :
    IsBasis (fun p : Binary => p ≠ 0) (fun p => {x : ℚ × ℚ | atPair p x ≠ 0}) where
  nonempty := ⟨1, one_ne_zero⟩
  inter := by
    intro p q hp hq
    refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
    intro x hx
    change atPair (p*q) x ≠ 0 at hx
    rw [atPair, map_mul] at hx
    exact ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

private abbrev planeFilter := planeBasis.filter

private theorem planeFilter_neBot : NeBot planeFilter := by
  apply planeBasis.hasBasis.neBot_iff.mpr
  intro p hp
  by_contra hno
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra h
  apply hno
  refine ⟨(x 0, x 1), ?_⟩
  have he : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  change eval ![x 0, x 1] p ≠ 0
  rw [he]
  exact h

private def onPlane : Binary →+* Germ planeFilter ℚ :=
  (Germ.coeRingHom planeFilter).comp (RingHom.pi fun a => MvPolynomial.eval ![a.1,a.2])

private theorem onPlane_unit (p : Binary⁰) : IsUnit (onPlane p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨((fun x => (atPair p x)⁻¹) : Germ planeFilter ℚ), ?_⟩
  change ((fun x => atPair p x * (atPair p x)⁻¹) : Germ planeFilter ℚ) =
    ((fun _ : ℚ × ℚ => (1 : ℚ)) : Germ planeFilter ℚ)
  apply Germ.coe_eq.mpr
  have hp : ∀ᶠ x in planeFilter, atPair p x ≠ 0 :=
    planeBasis.hasBasis.mem_of_mem (mem_nonZeroDivisors_iff_ne_zero.mp p.property)
  exact hp.mono fun _ hx => mul_inv_cancel₀ hx

private def onPlaneFrac : PlaneField →+* Germ planeFilter ℚ :=
  IsLocalization.lift onPlane_unit

private theorem represent (a : Germ planeFilter ℚ) :
    ∃ u : ℚ × ℚ → ℚ, a = (u : Germ planeFilter ℚ) := by
  induction a using Germ.inductionOn with
  | h u => exact ⟨u, rfl⟩

private theorem specialize_plane (f : Binary) (r s : PlaneField) (u v : ℚ × ℚ → ℚ)
    (hu : onPlaneFrac r = (u : Germ planeFilter ℚ))
    (hv : onPlaneFrac s = (v : Germ planeFilter ℚ)) :
    onPlaneFrac (MvPolynomial.aeval ![r,s] f) =
      ((fun a => atPair f (u a, v a)) : Germ planeFilter ℚ) := by
  let A := onPlaneFrac.comp (MvPolynomial.aeval (R := ℚ) ![r,s]).toRingHom
  let B : Binary →+* Germ planeFilter ℚ :=
    (Germ.coeRingHom planeFilter).comp (RingHom.pi fun a => MvPolynomial.eval ![u a,v a])
  have he : A = B := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact RingHom.congr_fun (Subsingleton.elim (A.comp C) (B.comp C)) c
    · intro i
      change onPlaneFrac (MvPolynomial.aeval ![r,s] (X i : Binary)) =
        ((fun a => MvPolynomial.eval ![u a,v a] (X i)) : Germ planeFilter ℚ)
      simp only [aeval_X, eval_X]
      fin_cases i
      · exact hu
      · exact hv
  exact RingHom.congr_fun he f

/-- Injectivity of a binary rational polynomial extends to the plane function field. -/
theorem injective_planeField {f : Binary} (hi : Function.Injective (atPair f)) :
    Function.Injective (fun p : PlaneField × PlaneField =>
      MvPolynomial.aeval ![p.1,p.2] f) := by
  let : NeBot planeFilter := planeFilter_neBot
  rintro ⟨r,s⟩ ⟨r',s'⟩ he
  obtain ⟨u,hu⟩ := represent (onPlaneFrac r)
  obtain ⟨v,hv⟩ := represent (onPlaneFrac s)
  obtain ⟨u',hu'⟩ := represent (onPlaneFrac r')
  obtain ⟨v',hv'⟩ := represent (onPlaneFrac s')
  have hh := congrArg onPlaneFrac he
  change onPlaneFrac (MvPolynomial.aeval ![r,s] f) =
    onPlaneFrac (MvPolynomial.aeval ![r',s'] f) at hh
  rw [specialize_plane f r s u v hu hv, specialize_plane f r' s' u' v' hu' hv'] at hh
  have hpair : ∀ᶠ a in planeFilter, (u a, v a) = (u' a, v' a) :=
    (Germ.coe_eq.mp hh).mono fun _ h => hi h
  apply Prod.ext
  · apply onPlaneFrac.injective
    change onPlaneFrac r = onPlaneFrac r'
    rw [hu,hu']
    exact Germ.coe_eq.mpr (hpair.mono fun _ e => congrArg Prod.fst e)
  · apply onPlaneFrac.injective
    change onPlaneFrac s = onPlaneFrac s'
    rw [hv,hv']
    exact Germ.coe_eq.mpr (hpair.mono fun _ e => congrArg Prod.snd e)

/-- Every rational self-map preserving an injective pencil fixes the generic point. -/
theorem generic_rigidity {f : Binary} (hi : Function.Injective (atPair f))
    {r s : PlaneField} (he : MvPolynomial.aeval ![r,s] f = algebraMap Binary PlaneField f) :
    (r,s) = (algebraMap Binary PlaneField (X 0), algebraMap Binary PlaneField (X 1)) := by
  apply injective_planeField hi
  change MvPolynomial.aeval ![r,s] f = MvPolynomial.aeval
    ![algebraMap Binary PlaneField (X 0), algebraMap Binary PlaneField (X 1)] f
  rw [he]
  let φ := algebraMap Binary PlaneField
  have hx : (fun i : Fin 2 => φ (X i)) = ![φ (X 0), φ (X 1)] := by
    funext i
    fin_cases i <;> rfl
  have hc : φ.comp (algebraMap ℚ Binary) = algebraMap ℚ PlaneField := Subsingleton.elim _ _
  calc
    φ f = φ (MvPolynomial.aeval X f) := by rw [aeval_X_left_apply]
    _ = MvPolynomial.aeval ![φ (X 0), φ (X 1)] f := by
      rw [MvPolynomial.map_aeval, hx, hc]
      rfl

end MO21003
#print axioms MO21003.generic_rigidity
