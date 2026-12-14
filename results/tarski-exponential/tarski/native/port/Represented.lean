import RawEquivalence
import CrossReal

/-! Existence of a complete ordered exponential field carrying the
operation-level real Schanuel statement. -/
namespace TarskiCross
open TarskiExponentialFunctionProblem

theorem represented (sc : RealSchanuelConjecture) :
    ∃ (R : Type) (add mul : R → R → R) (zero one : R)
      (neg : R → R) (le : R → R → Prop) (e inv : R → R),
      Raw R add mul zero one neg le e inv ∧ TarskiRaw.Statement R zero one add mul neg e :=
  ⟨ℝ, (· + ·), (· * ·), 0, 1, Neg.neg, (· ≤ ·), Real.exp, Inv.inv,
    real_raw, TarskiRaw.iff_statement.mp sc⟩

end TarskiCross
#print axioms TarskiCross.represented
#print TarskiCross.represented
