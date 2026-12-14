import OEIS.H1
import Threshold

/-! The statement and all-maximizers definition are by @Dugongue.
Use @Gallium71's reduction, @DPS0340's local classification and the all-real
threshold exclusion. This module does not import a statement with a placeholder. -/

namespace OMA.S_oeis_a000705

theorem main :
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m :=
  OMA.R_oeis_a000705_R1.main OMA.oeisH1 OMA.oeisH2

end OMA.S_oeis_a000705
