import Full
import Mathlib.Computability.PartrecCode

/-! A total partial-recursive program for the frozen ordered exponential field encoding. -/

namespace TarskiExponentialFunctionProblem
open FirstOrder

/-- A Gödel number in the image of the FC sentence encoding whose sentence is true in ℝ. -/
def TrueCode (n : ℕ) : Prop :=
  ∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n ∧ ℝ ⊨ φ

/-- The same code halts on every natural number. Both false sentences and numbers outside
the sentence encoding receive zero. This is a program existence theorem. -/
theorem exists_total_program :
    ∃ c : Nat.Partrec.Code, ∀ n : ℕ,
      (c.eval n).Dom ∧
      (c.eval n = Part.some 1 ↔ TrueCode n) ∧
      (c.eval n = Part.some 0 ↔ ¬ TrueCode n) := by
  obtain ⟨truth, ht, ht_spec⟩ :=
    (Language.Theory.isDecidable_completeTheory_iff ℝ).mp tarski_exponential_function_problem
  have parser : ComputablePred (fun n : ℕ =>
      ∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n) := OMA.solutionParser
  obtain ⟨valid, hv, hv_spec⟩ := ComputablePred.computable_iff.mp parser
  have comp : Computable (fun n => cond (valid n) (cond (truth n) (1 : ℕ) 0) 0) :=
    hv.cond (ht.cond (Computable.const 1) (Computable.const 0)) (Computable.const 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp comp.partrec)
  refine ⟨c, fun n => ?_⟩
  have hvn : (∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n) ↔
      valid n = true := Iff.of_eq (congrFun hv_spec n)
  have spec : TrueCode n ↔ valid n = true ∧ truth n = true := by
    rw [← hvn]
    constructor
    · rintro ⟨φ, rfl, hφ⟩
      exact ⟨⟨φ, rfl⟩, (ht_spec φ).mpr (Language.mem_completeTheory.mpr hφ)⟩
    · rintro ⟨⟨φ, rfl⟩, hφ⟩
      exact ⟨φ, rfl, Language.mem_completeTheory.mp ((ht_spec φ).mp hφ)⟩
  have value : c.eval n = Part.some (cond (valid n) (cond (truth n) 1 0) 0) := congrFun hc n
  rw [value, spec]
  exact ⟨trivial, by cases valid n <;> cases truth n <;> simp⟩

end TarskiExponentialFunctionProblem

#print axioms TarskiExponentialFunctionProblem.exists_total_program
