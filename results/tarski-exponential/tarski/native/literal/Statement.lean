import Export

/-!
Project the exact *type* of the original FC declaration. The first
segment is the ordinary lean4export output for the dependencies of the
type, in the same order as export of the theorem would visit them.
No theorem value of the upstream target is exported or trusted.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module :=
    `FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem }] {}
  let some (.thmInfo thm) := env.find?
    `TarskiExponentialFunctionProblem.tarski_exponential_function_problem
    | throw (IO.userError "missing original declaration")
  unless thm.levelParams.isEmpty do
    throw (IO.userError "unexpected universe parameters")
  M.run env do
    initState env
    dumpMetadata
    for c in thm.type.getUsedConstants do
      dumpConstant c
    IO.println (Json.mkObj [("statementStart", toJson true)]).compress
    let i ← dumpExpr thm.type
    IO.println (Json.mkObj [("statementType", toJson i)]).compress
