import Mathlib

/-! Independent expression of the target and two negative controls. -/
namespace Reference21003

def expected : Prop :=
  ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
    Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f))

def positive : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ,
    Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f)

def injectiveOnly : Prop :=
  ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
    Function.Injective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f))

end Reference21003
