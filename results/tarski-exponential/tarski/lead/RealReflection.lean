import AxBridge
import RankFinite
import RankReal

/-!
Real-coefficient reflection in every compatible DC extension. The entire
unbounded comparison here is independent of the numerical Schanuel theorem.
-/
namespace TarskiDC
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

theorem Level.finite_bound : Level.FiniteBound :=
  Level.finite_of_one Level.closed_rank_one

theorem Reg.real_regular_finite : Reg.RegularFinite :=
  Rank.regular_finite Level.finite_bound

theorem no_escape : NoEscape := Rank.no_escape Level.finite_bound

theorem real_reflection : FromReal dcTheory ℝ := from_real no_escape

theorem decidable_of_true_back (sc : RealSchanuelConjecture) (h : TrueBack dcTheory ℝ) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_two_pass sc no_escape h

theorem decidable_of_regular_range (sc : RealSchanuelConjecture) (h : Reg.RegularRange) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  decidable_of_true_back sc (Reg.regular_true_back h)

end TarskiDC
#print axioms TarskiDC.Level.finite_bound
#print axioms TarskiDC.no_escape
#print axioms TarskiDC.real_reflection
#print axioms TarskiDC.decidable_of_true_back
