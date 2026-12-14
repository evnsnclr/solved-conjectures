import Minimal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# The exact product in the Left to Solve problem

Statement and definition credited to @LordMike. The positivity and first
divisibility arguments adapt R1 (@LordMike in the file header, PR #176183
by @gdyan2022). We also need a second copy of each bad prime dividing c₄.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see ../results/alaoglu-erdos/lean/LICENSE-LTS.
-/

namespace OMA.S_wp_szpiro_s_conjecture

open Classical in
/-- Conductor, up to a bounded factor: `p` at multiplicative, `p ^ 2` at additive primes. -/
noncomputable def N (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors, if h : p.Prime then
    (haveI := Fact.mk h
     if (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] then p else p ^ 2)
  else 1

end OMA.S_wp_szpiro_s_conjecture

namespace Szpiro

open OMA.S_wp_szpiro_s_conjecture

theorem N_pos (W : WeierstrassCurve ℤ) : 0 < N W := by
  unfold N
  apply Finset.prod_pos
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  rw [dite_eq_left h]
  split
  · exact h.pos
  · exact pow_pos h.pos _

/-- At a bad prime the contribution to N always has order at least one.
If the prime divides c₄ it has order at least two. -/
theorem orders (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : ℕ) (hp : p.Prime) (hbad : p ∣ W.Δ.natAbs) :
    1 ≤ (N W).factorization p ∧ (p ∣ W.c₄.natAbs → 2 ≤ (N W).factorization p) := by
  have hm : p ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hbad, Int.natAbs_ne_zero.mpr hΔ⟩
  have hn := (N_pos W).ne'
  rw [← hp.dvd_iff_one_le_factorization hn, ← hp.pow_dvd_iff_le_factorization hn]
  have : Fact p.Prime := ⟨hp⟩
  unfold N
  constructor
  · refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hm)
    rw [dite_eq_left hp]
    split
    · exact dvd_rfl
    · exact dvd_pow_self _ (by decide)
  · intro h
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hm)
    rw [dite_eq_left hp, ite_eq_right (not_mult W p h)]

end Szpiro
