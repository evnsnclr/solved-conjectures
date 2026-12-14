import GeneralWitness
import ScalarMVT
import Secant

/-! Apply the scalar calculus in the actual DC scheme. The remaining local
input to the extraction theorem is the one-coordinate implicit graph. -/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] {n : ℕ}

theorem ScalarRules.ofDC (ha : Agrees N) (dc : DC N) : ScalarRules N where
  cont := fun h => h.continuousAt
  min := fun h => h.zero_of_min
  mean := fun h => mvt ha dc h

def Regular (f : M →+* N) (d : N → N) (x : Fin n → N) : Prop :=
  ∃ P : Fin n → Poly M n, (∀ i, ev f d (P i) x = 0) ∧ (jac f d P x).det ≠ 0

variable (f : M →+* N) (ha : Agrees N) (dc : DC N)
    (he : ExpLaws (E : N → N)) (implG : ImplicitLaw f E)
include ha dc he implG

theorem masked_dc (s : Fin n → Bool) (x : Fin n → N) :
    ∃ (a : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, Clean s (P i)) ∧ (∀ i, ev f E (P i) a = 0) ∧ (jac f E P a).det ≠ 0 ∧
      ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 :=
  masked_witness f ha dc (exp_cont he) (ScalarRules.ofDC ha dc) implG s x

theorem regular_dc (x : Fin n → N) :
    ∃ a, Regular f E a ∧ ∀ p, ev f E p x = 0 → ev f E p a = 0 := by
  obtain ⟨a,P,hP,hr,h⟩ := full_witness f ha dc (exp_cont he) (ScalarRules.ofDC ha dc) implG x
  exact ⟨a, ⟨P,hP,hr⟩, h⟩

end TarskiDC.Reg
#print axioms TarskiDC.Reg.ScalarRules.ofDC
#print axioms TarskiDC.Reg.masked_dc
#print axioms TarskiDC.Reg.regular_dc
