import OAI.NumberTheory.Vojta.Main
import WeakBL

/-! Instantiate the general deduction with OpenAI's two proved inputs. -/
open OAI.NumberTheory.Vojta

namespace MO21003

theorem weakBombieriLang {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG) : WeakBombieriLang K :=
  weakBombieriLang_of_strong geometric_and_arithmetic_setup strong_bombieri_lang hK

theorem weakBombieriLangRat : WeakBombieriLangRat :=
  weakBombieriLangRat_of_strong geometric_and_arithmetic_setup strong_bombieri_lang

end MO21003

#print axioms MO21003.weakBombieriLang
#print axioms MO21003.weakBombieriLangRat
