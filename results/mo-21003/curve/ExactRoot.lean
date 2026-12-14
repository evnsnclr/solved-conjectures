import NoPairing
import OMAStatements.S_mo_21003

/-!
# MO 21003, exact negative answer

Only the type of the frozen question is used. The imported proof of
MO21003.no_pairing was built without importing the question.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_21003.main) :=
  MO21003.no_pairing

#print OMA.disproof
#print axioms OMA.disproof
