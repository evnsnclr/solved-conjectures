import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.FinitePresentation

/-!
# Specialization of a point over a ring of germs

Finite type over ℚ gives a finite polynomial presentation. Representatives
of the images of the generators satisfy each defining equation eventually.
All the equations therefore hold at some common index of a nontrivial filter.
-/

open Filter MvPolynomial

namespace MO21003

/-- A finite type ℚ-algebra admitting a point over the germs of ℚ-valued
functions at a nontrivial filter admits a rational point. -/
theorem germ_point {ι : Type} (l : Filter ι) [l.NeBot] {A : Type} [CommRing A]
    [Algebra ℚ A] [Algebra.FiniteType ℚ A] (φ : A →+* Germ l ℚ) :
    Nonempty (A →+* ℚ) := by
  have hfp : Algebra.FinitePresentation ℚ A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, π, hπ, S, hS⟩ := hfp.out
  have rep (j : Fin n) : ∃ a : ι → ℚ, (a : Germ l ℚ) = φ (π (X j)) := by
    induction φ (π (X j)) using Germ.inductionOn with
    | _ a => exact ⟨a, rfl⟩
  choose a ha using rep
  let e (i : ι) : MvPolynomial (Fin n) ℚ →+* ℚ := eval (fun j => a j i)
  have he : (Germ.coeRingHom l).comp (RingHom.pi e) = φ.comp π.toRingHom := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    change ((fun i => e i (X j)) : Germ l ℚ) = φ (π (X j))
    simp only [e, eval_X]
    exact ha j
  have hs : ∀ᶠ i in l, ∀ p ∈ S, e i p = 0 := by
    apply (eventually_all_finset S).mpr
    intro p hp
    have hk : p ∈ RingHom.ker π.toRingHom := hS ▸ Ideal.subset_span hp
    have hzero := RingHom.congr_fun he p
    rw [RingHom.comp_apply φ, RingHom.mem_ker.mp hk, map_zero] at hzero
    exact Germ.coe_eq.mp (show ((fun i => e i p) : Germ l ℚ) = (fun _ : ι => (0 : ℚ)) from hzero)
  obtain ⟨i, hi⟩ := hs.exists
  refine ⟨π.toRingHom.liftOfSurjective hπ ⟨e i, ?_⟩⟩
  rw [← hS, Ideal.span_le]
  exact fun p hp => RingHom.mem_ker.mpr (hi p hp)

end MO21003

#print axioms MO21003.germ_point
