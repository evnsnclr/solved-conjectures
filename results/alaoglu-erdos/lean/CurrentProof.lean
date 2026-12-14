import AE.H1
import AE.Current

/-- Independent of the choice of the H2 implementation. -/
theorem OMA.rootWithCurrentH2 :
    ∀ (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂),
    ∃ k : ℤ, x = k :=
  OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.main
    OMA.fourForR1 OMA.currentH2
