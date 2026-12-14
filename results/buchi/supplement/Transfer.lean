import PastenSpecialization

/-!
# The conditional Pasten route

This theorem packages the exact intermediate implication for separate
replay. It has a finiteness hypothesis. The unconditional theorem in
BuchiRoot is independent of this file.
-/

namespace Buchi.Pasten

theorem from_pasten (h : rationalQuadratics.Finite) :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  of_finite_B27 (finite_B27_of_finite_rationalQuadratics h)

end Buchi.Pasten

#print axioms Buchi.Pasten.from_pasten
