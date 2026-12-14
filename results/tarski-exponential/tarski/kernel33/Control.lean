import Lean

/-! A small negative control on the same 4.33.1 kernel entry point. -/
open Lean

def main (_ : List String) : IO Unit := do
  let env := (← mkEmptyEnvironment (trustLevel := 0)).toKernelEnv
  let proposition := mkForall `p .default (mkSort .zero)
    (mkForall `h .default (mkBVar 0) (mkBVar 1))
  let proof := mkLambda `p .default (mkSort .zero)
    (mkLambda `h .default (mkBVar 0) (mkBVar 0))
  let test := fun (value : Expr) => Declaration.thmDecl {
    name := `control, levelParams := [], type := proposition, value }
  let .ok _ := env.addDeclCore 0 0 (test proof) none
    | throw (IO.userError "rejected the well-typed identity proof")
  let .error _ := env.addDeclCore 0 0 (test (mkSort .zero)) none
    | throw (IO.userError "accepted an ill-typed proof")
  IO.println "CONTROL accepted the identity proof and rejected a term of the wrong type"
