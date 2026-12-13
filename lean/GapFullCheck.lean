import GapCertified
import MovingClosed
import GapDegreeClosed

/-!
This theorem collects the separate proofs for a single exported term check.
Both proofs of the indexed result are kept in the conjunction. They have
different downstream proofs and share the same external linear forms theorem.
-/
namespace Gap364

theorem full_check :
    (Reference364.FormalTarget ∧ Reference364.PositiveTriples ∧
      PositiveStrong ∧ SimpleBound ∧ ExponentCeiling ∧ FiniteConsecutive) ∧
    (∃ (c : ℝ) (_h : c > 0), ∀ n a b : ℕ, 0 < a → a < b →
      n.Powerful → (n+a).Powerful → (n+b).Powerful →
      (n : ℝ) ^ c < (b : ℝ)) ∧
    Moving.MovingQuartic ∧ Quartic.Input ∧ Reference364.FormalTarget ∧
    Degree.Affine Degree.D ∧ 0 < Degree.power Degree.D ∧ Degree.EventuallyAt Degree.D :=
  ⟨certified, all_powerful_triples, Moving.moving_quartic, Moving.quartic_input,
    Moving.strong, Degree.affine, Degree.power_pos Degree.D, Degree.eventual⟩

end Gap364

#print axioms Gap364.full_check
#print Gap364.full_check
