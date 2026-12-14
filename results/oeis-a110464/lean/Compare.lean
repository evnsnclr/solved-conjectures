import OddCA
import Reference

/-!
Check the type inferred for the compiled proof against a separately authored
Mathlib-only statement. The proof module never imports these comparisons.
-/

namespace Independent110464

theorem type_eq : (type_of% @OMA.S_oeis_a110464.main) = Reference := rfl

theorem equivalence : (type_of% @OMA.S_oeis_a110464.main) ↔ Reference :=
  ⟨fun h => h, fun h => h⟩

theorem verified : Reference := OMA.S_oeis_a110464.main

end Independent110464

#print axioms OMA.S_oeis_a110464.main
#print axioms OddCA.shared
#print axioms OddCA.include_one
#print axioms OddCA.maxExp_of_odd
#print axioms OddCA.no_two_ties
#print axioms Independent110464.type_eq
#print axioms Independent110464.equivalence
#print axioms Independent110464.verified
