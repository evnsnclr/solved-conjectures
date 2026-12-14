import Every

/-!
The theorem elaborator keeps the evidence for the real numeral 2 in its type.
The ordinary definition elaborator extracts that evidence as a separate theorem
in Expected.initial. Here we elaborate the very same proposition directly as
a type, keeping its literal evidence inline. The declaration and the equality
below go through Lean's kernel. No proof-side source or object is imported.
-/

open OEIS705

open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Term.elabType (← `(crossing 0 = 1 ∧ ¬ Wins 2 2))
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  addDecl (.defnDecl {
    name := `Expected.initialAligned
    levelParams := []
    type := mkSort .zero
    value := t
    hints := .abbrev
    safety := .safe
  })

example : Expected.initialAligned = Expected.initial := rfl
example : Expected.initialAligned = (crossing 0 = 1 ∧ ¬ Wins 2 2) := rfl

set_option pp.all true in
#print Expected.initialAligned
#print axioms Expected.initialAligned
