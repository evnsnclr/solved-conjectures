import Conductor
import OAI.NumberTheory.ABC.Basic

/-!
# The common divisor and the radical

We use Hindry's argument in Oesterlé, Bourbaki 694, §I.3. Compare also
S. Høystad, SzpiroKO/Content.lean (1e71d9d0), for the useful formulation
with an arbitrary common divisor and a divisor of the product. Here the
input is p-adic minimality, the conductor is the LTS product and all the
local inequalities use k = vₚ(6)+1. See the accompanying credit record.
-/

namespace Szpiro

open OMA.S_wp_szpiro_s_conjecture
open OAI.NumberTheory.ABC (radical)

variable {W : WeierstrassCurve ℤ} {g m p : ℕ}

/-- Every prime divisor of 1728 divides 6. -/
private theorem small (hp : p.Prime) (h : p ∣ 1728) : p ∣ 6 :=
  hp.dvd_of_dvd_pow (n := 6) (h.trans (by decide : 1728 ∣ 6 ^ 6))

/-- Orders of the common divisor, including the cases of a zero invariant.
Use divisibility directly when the invariant vanishes. -/
private theorem content_orders
    (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hg : 0 < g) (ha : g ∣ W.c₄.natAbs ^ 3) (hb : g ∣ W.c₆.natAbs ^ 2)
    (hd : g ∣ 1728 * W.Δ.natAbs) (hp : p.Prime) :
    g.factorization p ≤ 12 * (6 : ℕ).factorization p + 10 ∧
    ((6 : ℕ).factorization p = 0 → 0 < g.factorization p → 2 ≤ (N W).factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  let k := (6 : ℕ).factorization p + 1
  have hk : ¬ p ^ k ∣ 6 := by
    rw [hp.pow_dvd_iff_le_factorization (by decide)]
    exact Nat.not_succ_le_self _
  constructor
  · by_contra! h
    apply minimal_obstruction W p hΔ (hmin p) k hk
    constructor
    · by_cases h₄ : W.c₄.natAbs = 0
      · rw [h₄]
        exact dvd_zero _
      have h₃ := (Nat.factorization_le_iff_dvd hg.ne' (pow_ne_zero 3 h₄)).mpr ha p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h₃
      rw [hp.pow_dvd_iff_le_factorization h₄]
      unfold k
      omega
    · by_cases h₆ : W.c₆.natAbs = 0
      · rw [h₆]
        exact dvd_zero _
      have h₂ := (Nat.factorization_le_iff_dvd hg.ne' (pow_ne_zero 2 h₆)).mpr hb p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h₂
      rw [hp.pow_dvd_iff_le_factorization h₆]
      unfold k
      omega
  · intro he hr
    have hpg := (hp.dvd_iff_one_le_factorization hg.ne').mpr hr
    rcases hp.dvd_mul.mp (hpg.trans hd) with hs | hbad
    · have := hp.factorization_pos_of_dvd (by decide : 6 ≠ 0) (small hp hs)
      omega
    · exact (orders W hΔ p hp hbad).2 (hp.dvd_of_dvd_pow (hpg.trans ha))

/-- If a common divisor is already as large as the discriminant, no abc
estimate is needed. This bound will handle both exceptional j-invariants. -/
theorem content_dvd
    (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hg : 0 < g) (ha : g ∣ W.c₄.natAbs ^ 3) (hb : g ∣ W.c₆.natAbs ^ 2)
    (hd : g ∣ 1728 * W.Δ.natAbs) :
    g ∣ 6 ^ 22 * N W ^ 5 := by
  have hn := N_pos W
  apply (Nat.factorization_prime_le_iff_dvd hg.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨h, hc⟩ := content_orders hΔ hmin hg ha hb hd hp
  by_cases hs : (6 : ℕ).factorization p = 0
  · by_cases ht : 0 < g.factorization p
    · have := hc hs ht
      omega
    · omega
  · omega

private theorem radical_order (m p : ℕ) : (radical m).factorization p ≤ 1 := by
  change (∏ q ∈ m.primeFactors, q).factorization p ≤ 1
  rw [Nat.factorization_prod_apply (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)]
  by_cases hp : p ∈ m.primeFactors
  · rw [Finset.sum_eq_single_of_mem p hp]
    · exact (Nat.prime_of_mem_primeFactors hp).factorization_self.le
    · intro q hq hne
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply,
        ite_eq_right hne]
  · rw [Finset.sum_eq_zero]
    · decide
    · intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply,
        ite_eq_right hne]

/-- The local arithmetic behind the bound. A prime of the radical either
has another source of support, or is paid for by the extra power from N.
The extra four powers of 6 allow for both small primes. -/
private theorem combine {r a b e n q : ℕ}
    (h₃ : r ≤ 3 * a) (h₂ : r ≤ 2 * b) (ht : r ≤ 12 * e + 10)
    (hq : q ≤ 1) (hc : e = 0 → 0 < r → 2 ≤ n)
    (hs : 0 < q → 0 < a + b + e + n) :
    r + q ≤ 4 * e + (a + b + n) := by
  by_cases he : e = 0
  · by_cases hr : 0 < r
    · have := hc he hr
      omega
    · by_cases h : 0 < q
      · have := hs h
        omega
      · omega
  · omega

/-- Full local to global divisibility for nonzero invariants. We need only
that the primitive product divides the original product. -/
theorem content_radical_dvd
    (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hx : 0 < W.c₄.natAbs) (hy : 0 < W.c₆.natAbs)
    (hg : 0 < g) (ha : g ∣ W.c₄.natAbs ^ 3) (hb : g ∣ W.c₆.natAbs ^ 2)
    (hd : g ∣ 1728 * W.Δ.natAbs)
    (hm : m ∣ W.c₄.natAbs ^ 3 * W.c₆.natAbs ^ 2 * (1728 * W.Δ.natAbs)) :
    g * radical m ∣ 6 ^ 4 * (W.c₄.natAbs * W.c₆.natAbs * N W) := by
  have hn := N_pos W
  have hR : 0 < radical m := Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro p hp
  have h₃ := (Nat.factorization_le_iff_dvd hg.ne' (pow_ne_zero 3 hx.ne')).mpr ha p
  have h₂ := (Nat.factorization_le_iff_dvd hg.ne' (pow_ne_zero 2 hy.ne')).mpr hb p
  obtain ⟨ht, hc⟩ := content_orders hΔ hmin hg ha hb hd hp
  rw [Nat.factorization_mul hg.ne' hR.ne', Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) hn.ne', Nat.factorization_mul hx.ne' hy.ne']
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h₃ h₂ ⊢
  apply combine h₃ h₂ ht (radical_order m p) hc
  intro hq
  have hdvd : p ∣ m := ((hp.dvd_iff_one_le_factorization hR.ne').mpr hq).trans
    (Nat.prod_primeFactors_dvd m)
  rcases hp.dvd_mul.mp (hdvd.trans hm) with hxy | ht'
  · rcases hp.dvd_mul.mp hxy with hx' | hy'
    · have := hp.factorization_pos_of_dvd hx.ne' (hp.dvd_of_dvd_pow hx')
      omega
    · have := hp.factorization_pos_of_dvd hy.ne' (hp.dvd_of_dvd_pow hy')
      omega
  · rcases hp.dvd_mul.mp ht' with hs | hbad
    · have := hp.factorization_pos_of_dvd (by decide : 6 ≠ 0) (small hp hs)
      omega
    · have := (orders W hΔ p hp hbad).1
      omega

end Szpiro
