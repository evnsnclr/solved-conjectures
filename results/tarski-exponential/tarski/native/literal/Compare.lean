import FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem

/-!
Comparison of expressions and actual declaration kinds. The imported
problem declaration has an admitted body. This diagnostic takes its
type, without using its body as a proof.
-/
namespace OriginalTarskiCheck
open Lean FirstOrder TarskiExponentialFunctionProblem

def fromUpstream : Prop := type_of% @TarskiExponentialFunctionProblem.tarski_exponential_function_problem
def written : Prop := (Language.orderedExpField.completeTheory ℝ).IsDecidable

theorem same :
    (type_of% @TarskiExponentialFunctionProblem.tarski_exponential_function_problem) =
      (Language.orderedExpField.completeTheory ℝ).IsDecidable := rfl

theorem sameConditional :
    (type_of% @TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture) =
      (RealSchanuelConjecture → (Language.orderedExpField.completeTheory ℝ).IsDecidable) := rfl

set_option pp.all true in
#check (type_of% @TarskiExponentialFunctionProblem.tarski_exponential_function_problem)

#print axioms same
#print axioms sameConditional
#print axioms TarskiExponentialFunctionProblem.tarski_exponential_function_problem
#print axioms TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture
#print axioms TarskiExponentialFunctionProblem.realSchanuelConjecture_of_schanuelConjecture

run_cmd do
  let env ← getEnv
  let root := ``TarskiExponentialFunctionProblem.tarski_exponential_function_problem
  let cond := ``TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture
  let some (.thmInfo r) := env.find? root | throwError "not the original theorem"
  let some (.defnInfo a) := env.find? ``fromUpstream | throwError "missing type_of% witness"
  let some (.defnInfo b) := env.find? ``written | throwError "missing literal expression"
  let some (.thmInfo eq) := env.find? ``same | throwError "missing reflexivity proof"
  let bridge := ``TarskiExponentialFunctionProblem.realSchanuelConjecture_of_schanuelConjecture
  for decl in [root,cond,bridge] do
    let some idx := env.getModuleIdxFor? decl | throwError "not imported"
    unless env.header.moduleNames[idx]! == `FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem do
      throwError "wrong module"
  unless r.levelParams.isEmpty do throwError "unexpected universe parameter"
  let ax ← collectAxioms root
  let cx ← collectAxioms cond
  let ea ← collectAxioms ``same
  let ec ← collectAxioms ``sameConditional
  let sc ← collectAxioms bridge
  let ty ← collectAxioms ``fromUpstream
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name.toString.startsWith "FormalConjectures" then
      let ds := data.imports.toList.map fun i => i.module.toString
      IO.println ("FC_HEADER " ++ name.toString ++ " " ++ String.intercalate " " ds)
  IO.println "BEGIN_ORIGINAL_EXPRESSION"
  IO.println (reprStr r.type)
  IO.println "END_ORIGINAL_EXPRESSION"
  logInfo m!"type constants = {r.type.getUsedConstants}"
  logInfo m!"upstream expression = type_of% (Expr.equal) = {r.type.equal a.value}"
  logInfo m!"upstream expression = written (Expr.equal) = {r.type.equal b.value}"
  logInfo m!"reflexivity dependencies = {eq.value.getUsedConstants}"
  unless r.type.equal a.value && r.type.equal b.value do
    throwError "literal type mismatch"
  unless ax.contains ``sorryAx && cx.contains ``sorryAx do
    throwError "unexpected upstream placeholder status"
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  unless (ea ++ ec ++ sc ++ ty).all (fun n => allowed.contains n) do
    throwError "unexpected axiom in comparison or specialization"
  unless (ax ++ cx).all (fun n => allowed.contains n || n == ``sorryAx) do
    throwError "unexpected axiom in placeholders"
  if eq.value.getUsedConstants.contains root then
    throwError "comparison depended on the admitted proof"
  logInfo "original_type_check_passed"

end OriginalTarskiCheck
