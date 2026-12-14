import DefFixed
import NewtonLift
import DependentLift

/-! Regular real exponential points lift in definably complete fields
with full residue. No auxiliary minimum scheme is needed. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open ArchimedeanClass MvPolynomial
namespace TarskiDC
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n l : ℕ} (hA : Agrees K) (hE : ExpLaws (E : K → K)) (hD : DC K) (hR : FullResidue K)

include hA hD in
theorem newton_fixed (g : Fin l → Fin n) (P : Equations n l) :
    NewtonFixedPoint (E : K → K) g P := by
  intro B c r T hr hm hc
  exact Defs.definable_fixed hA hD (T := T)
    (fun _ u i => Defs.newtonTerm hA g P B u i) hr hm hc

include hA hE hD hR in
theorem fixed_lift (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hr : (expJac g P a).det ≠ 0)
    (he : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) :
    ∃! z : Coordinates n l → K, (∀ i, z (.inr i) = E (z (.inl (g i)))) ∧
      stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧ ∀ k, aeval z (P k) = 0 := by
  obtain ⟨z,hz,hst,hf,hp⟩ := newton E g P a hE hR (newton_fixed hA hD g P) ha hr he
  refine ⟨z, ⟨hz,hst,hf,hp⟩, ?_⟩
  rintro w ⟨hw,hst',hf',hp'⟩
  exact unique_regular hE g P w z hf' hf (hst.trans hst'.symm) hw hz hp' hp (hst'.symm ▸ hr)

include hA hE hD hR in
theorem lift_regular (sc : RealSchanuelConjecture) (g : Fin l → Fin n)
    (hg : Function.Injective g) (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hr : (expJac g P a).det ≠ 0)
    (he : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) :
    ∃! z : Coordinates n l → K, (∀ i, z (.inr i) = E (z (.inl (g i)))) ∧
      stdPart ∘ z = a ∧ BoundedField z := by
  let e : AddChar K K := ⟨E,hE.zero,hE.add⟩
  exact existsUnique_lift sc g hg P a (fun z => ∀ i, z (.inr i) = E (z (.inl (g i))))
    ha hr he (fun z hz => expRelations_of_addChar e g z hz)
    (fun Q hQ hrQ => fixed_lift hA hE hD hR g Q a hQ hrQ he)

#print axioms fixed_lift
#print axioms lift_regular
end TarskiDC
