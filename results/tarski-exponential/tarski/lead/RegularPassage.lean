import Implicit
import RegularTransfer

/-! Unconditional extraction of regular witnesses in the DC scheme, and
the two resulting sufficient conditions for the root. -/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

theorem implicitDC : AllImplicit := by
  intro M N _ _ _ _ _ _ _ f a dc he
  exact implicit_curve f a dc he

variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [L.Structure N] {n : ℕ}

/-- Keep every algebraic relation over M on the original graph while
obtaining a regular root. No nonsingularity assumption on the input. -/
theorem regular_witness (f : M →+* N) (a : Agrees N) (hn : N ⊨ dcTheory)
    (x : Fin n → N) :
    ∃ y, Regular f E y ∧ ∀ p, ev f E p x = 0 → ev f E p y = 0 :=
  from_dc implicitDC a hn f x

theorem masked_regular_witness (f : M →+* N) (a : Agrees N) (hn : N ⊨ dcTheory)
    (s : Fin n → Bool) (x : Fin n → N) :
    ∃ (y : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, Clean s (P i)) ∧ (∀ i, ev f E (P i) y = 0) ∧ (jac f E P y).det ≠ 0 ∧
      ∀ p, Clean s p → ev f E p x = 0 → ev f E p y = 0 := by
  let : TopologicalSpace N := Preorder.topology N
  let : OrderTopology N := ⟨rfl⟩
  have he := exp_laws a ((base_iff N).mp (Theory.model_union_iff.mp hn).1).1
  have hd := ((dc_model_iff N).mp hn).2
  exact masked_dc f a hd he (implicit_curve f a hd he) s x

theorem regular_no_escape (h : RegularFinite) : NoEscape :=
  noEscape_of_regular implicitDC h

theorem regular_true_back (h : RegularRange) : TrueBack dcTheory ℝ :=
  trueBack_of_regular implicitDC h

theorem decidable_of_regular (sc : RealSchanuelConjecture)
    (hfin : RegularFinite) (hrange : RegularRange) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_regular sc implicitDC hfin hrange

end TarskiDC.Reg
#print axioms TarskiDC.Reg.masked_regular_witness
#print axioms TarskiDC.Reg.regular_witness
#print axioms TarskiDC.Reg.decidable_of_regular
