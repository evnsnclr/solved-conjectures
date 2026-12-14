import RamanujanOEIS
import Reference
import DeepReference

/-! This check imports the solved application and only Mathlib-based references. -/
example : OMA.S_oeis_a000705.IsSHC = Reference.IsSHC := rfl
example : (type_of% @OMA.S_oeis_a000705.main) = Reference.root := rfl
example : OMA.R_oeis_a000705_R1.H1 = Reference.h1 := rfl
example : OMA.R_oeis_a000705_R1.H2 = Reference.h2 := rfl
example : (type_of% @OMA.R_oeis_a000705_R1.main) =
    (Reference.h1 → Reference.h2 → Reference.root) := rfl
example : Reference.h1 := OMA.oeisH1
example : Reference.h2 := OMA.oeisH2
example : Reference.root := OMA.S_oeis_a000705.main
example : (type_of% @ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture) =
    DeepReference.root := rfl
example : (type_of% @OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture) =
    DeepReference.four := rfl

#check @OMA.S_oeis_a000705.main
#print OMA.S_oeis_a000705.IsSHC
#print OMA.R_oeis_a000705_R1.H2
#print axioms OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled
#print axioms OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture
#print axioms ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
#print axioms OMA.R_oeis_a000705_R1.shc_common_exponent
#print axioms OMA.R_oeis_a000705_R1.main
#print axioms OMA.oeisH1
#print axioms OMA.threshold_base_two
#print axioms OMA.oeisH2
#print axioms OMA.S_oeis_a000705.main
