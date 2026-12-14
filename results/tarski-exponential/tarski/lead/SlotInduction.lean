import ZeroSlots
import RealReflection

/-! Induction for arbitrary finite systems, with no bound on nesting or arity. -/
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

def BoundsStep : Prop := ∀ {l : ℕ}, 0 < l → Below l → BoundedAt l
def DescentStep : Prop := ∀ {l : ℕ}, 0 < l → Below l → BoundedAt l → Below (l+1)

theorem below_all (hb : BoundsStep) (hd : DescentStep) (l : ℕ) : Below (l+1) := by
  induction l with
  | zero => exact below_one
  | succ l ih =>
    have hl : 0 < l + 1 := Nat.succ_pos l
    apply @hd (l+1) hl
    · exact ih
    · apply @hb (l+1) hl
      exact ih

theorem range_of_steps (hb : BoundsStep) (hd : DescentStep) : RegularRange := by
  intro M K _ _ _ _ _ _ _ _ a b hm hn f hf he n x hx
  let s : Fin n → Bool := fun _ => true
  apply below_all hb hd (slots s) (f := f) ⟨a,b,hm,hn,hf,he⟩ s (Nat.lt_succ_self _) x
  obtain ⟨P,hz,hr⟩ := hx
  exact ⟨P,fun i => clean_all (P i),hz,hr⟩

theorem true_back_of_steps (hb : BoundsStep) (hd : DescentStep) : TrueBack dcTheory ℝ :=
  regular_true_back (range_of_steps hb hd)

theorem decide_of_steps (sc : RealSchanuelConjecture) (hb : BoundsStep) (hd : DescentStep) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  TarskiDC.decidable_of_true_back sc (true_back_of_steps hb hd)

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.true_back_of_steps
#print axioms TarskiDC.Reg.Signed.decide_of_steps
