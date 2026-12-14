import GradedUnit
import Chart
import Obstruction

/-! A character with a nontrivial relation with independent coefficients
must be injective. Its extension to the fraction field retains its values. -/
open Polynomial
open scoped nonZeroDivisors
namespace MO21003
variable {k K ι : Type} [Field k] [Field K] [CharZero k] [Algebra k K] [Fintype ι]
    (R : Subalgebra k K)

theorem character_injective (ht : Algebra.trdeg k K = 1)
    {a : ι → K} (ha : LinearIndependent k a)
    (hc : ∀ z : K, IsAlgebraic k z → z ∈ Set.range (algebraMap k K))
    {z : ι → R} {j : ι} (hj : z j = 1)
    (θ : R →ₐ[k] K) (he : ∑ i, a i * θ (z i) = 0) : Function.Injective θ := by
  have htr : ∃ w : R, Transcendental k (θ w) := by
    by_contra! h
    have hg (i : ι) : IsAlgebraic k (θ (z i)) := by
      by_contra hh
      exact h (z i) hh
    have hm := independent_over_algebraic hc ha (AlgHom.id k K) _ hg he j
    rw [hj,map_one] at hm
    exact one_ne_zero hm
  obtain ⟨w,hw⟩ := htr
  let S := (aeval (R := k) w).range
  have hi : Function.Injective (θ.comp S.val) := by
    intro u v huv
    obtain ⟨p,hp⟩ := u.property
    obtain ⟨q,hq⟩ := v.property
    change aeval w p = u.val at hp
    change aeval w q = v.val at hq
    have heq : p = q := by
      apply transcendental_iff_injective.mp hw
      rw [aeval_algHom_apply θ,aeval_algHom_apply θ,hp,hq]
      exact huv
    exact Subtype.ext (hp.symm.trans (heq ▸ hq))
  have hpos : 1 ≤ Algebra.trdeg k S := by
    let w' : S := ⟨w,X,aeval_X w⟩
    have hw' : Transcendental k w' := by
      apply transcendental_iff_injective.mpr
      intro p q h
      apply transcendental_iff_injective.mp hw
      change aeval ((θ.comp S.val) w') p = aeval ((θ.comp S.val) w') q
      rw [aeval_algHom_apply (θ.comp S.val), aeval_algHom_apply (θ.comp S.val),h]
    have h : AlgebraicIndependent k (fun _ : Unit => w') :=
      (algebraicIndependent_singleton_iff ()).mpr hw'
    simpa using h.cardinalMk_le_trdeg
  have hd : Algebra.trdeg k R ≤ 1 := (trdeg_le_of_injective R.val Subtype.val_injective).trans_eq ht
  have : FaithfulSMul k S := (faithfulSMul_iff_algebraMap_injective k S).mpr
    (algebraMap k S).injective
  have : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).mpr Subtype.val_injective
  rw [← trdeg_add_eq k S (A := ↥R)] at hd
  have hn : Algebra.trdeg S R = 0 := by
    apply Cardinal.add_one_inj.mp
    rw [zero_add]
    rw [add_comm]
    exact le_antisymm ((add_le_add hpos le_rfl).trans hd) le_self_add
  have := trdeg_eq_zero_iff.mp hn
  apply (injective_iff_map_eq_zero θ).mpr
  intro y hy
  by_contra hy'
  obtain ⟨c,hc',b,hb⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := S) y).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hy')
  apply hc'
  apply hi
  rw [map_zero]
  change θ (algebraMap S R c) = 0
  rw [hb,map_mul,hy,zero_mul]

theorem residual_embedding [IsFractionRing R K] (ht : Algebra.trdeg k K = 1)
    {a : ι → K} (ha : LinearIndependent k a)
    (hc : ∀ z : K, IsAlgebraic k z → z ∈ Set.range (algebraMap k K))
    {z : ι → R} {j : ι} (hj : z j = 1)
    (θ : R →ₐ[k] K) (he : ∑ i, a i * θ (z i) = 0) (hθ : θ ≠ R.val) :
    ∃ σ : K →ₐ[k] K, σ ≠ AlgHom.id k K := by
  have hi := character_injective R ht ha hc hj θ he
  let σ : K →ₐ[k] K := IsFractionRing.liftAlgHom (g := θ) hi
  refine ⟨σ,fun e => hθ ?_⟩
  ext x
  have hv : σ (algebraMap R K x) = θ x := IsFractionRing.lift_algebraMap (g := θ.toRingHom) hi x
  rw [e] at hv
  exact hv.symm

open MvPolynomial in
theorem alternate_of_embedding {f : Binary} (σ : K2 →ₐ[base f] K2)
    (hn : σ ≠ AlgHom.id (base f) K2) : AlternatePoint f := by
  have hσ : σ (algebraMap Binary K2 f) = algebraMap Binary K2 f :=
    σ.commutes ⟨_,IntermediateField.mem_adjoin_simple_self ℚ _⟩
  let ι := algebraMap Binary PlaneField
  let φ := σ.toRingHom.comp ι
  have hx : (fun i : Fin 2 => φ (MvPolynomial.X i)) = ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1)] := by
    funext i
    fin_cases i <;> rfl
  have hc : φ.comp (algebraMap ℚ Binary) = algebraMap ℚ PlaneField := Subsingleton.elim _ _
  have he : MvPolynomial.aeval ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1)] f = ι f := by
    calc
      _ = φ (MvPolynomial.aeval MvPolynomial.X f) := by
        rw [MvPolynomial.map_aeval, hx, hc]
        rfl
      _ = ι f := by rw [MvPolynomial.aeval_X_left_apply]; exact hσ
  refine ⟨φ (MvPolynomial.X 0),φ (MvPolynomial.X 1),he,fun e => hn ?_⟩
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj e
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.injective_comp_algebraMap (A := Binary)
  change φ = ι
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp MvPolynomial.C) (ι.comp MvPolynomial.C)) c
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁

end MO21003
#print axioms MO21003.residual_embedding
#print axioms MO21003.alternate_of_embedding
