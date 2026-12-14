import AE.H1
import AE.Original

/-! Exact FC statement. The imported reduction and the original H2 are proved separately.
The OpenAI four-exponentials theorem supplies the first argument. -/

namespace ColossallyAbundantNumber

theorem alaoglu_erdos_prime_powers_rational_conjecture (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  exact OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.main
    OMA.fourForR1 OMA.originalH2 p q x hp hq hpq hr₁ hr₂

end ColossallyAbundantNumber
