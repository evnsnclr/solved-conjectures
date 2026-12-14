import RamanujanMO
import Reference

-- Mathlib-only definitions, checked separately against the actual LTS environment.
example : OMA.S_mo_281938.IsSHC = Reference.IsSHC := rfl
example : (type_of% @OMA.S_mo_281938.main) = Reference.root := rfl
example : OMA.R_mo_281938_R1.H1 = Reference.h1 := rfl
example : OMA.R_mo_281938_R1.H2 = Reference.h2 := rfl
example : OMA.R_mo_281938_R1.H3 = Reference.h3 := rfl
example : (type_of% @OMA.R_mo_281938_R1.main) =
    (Reference.h1 → Reference.h2 → Reference.h3 → Reference.root) := rfl
example : (type_of% @ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture) =
    Reference.primePowers := rfl
example : (type_of% @OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture) =
    Reference.four := rfl
#check OMA.S_mo_281938.main
#print OMA.S_mo_281938.IsSHC
#print OMA.R_mo_281938_R1.H3
#print axioms OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture
#print axioms ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
#print axioms OMA.mo281938Threshold
#print axioms OMA.mo281938H3
#print axioms OMA.mo281938H1
#print axioms OMA.mo281938H2
#print axioms OMA.R_mo_281938_R1.main
#print axioms OMA.S_mo_281938.main
