import Mathlib

-- Adapted for A110464 from kimihiro64/alaoglu-erdos-lean, CAFormula.lean,
-- 54e2ba752ca1be47580d781b77fc6920b65b4584. Use the pinned Mathlib import,
-- omit the product lemma, nonnegativity lemma and unrestricted maximizers.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/proofs/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_or_semiprime_ratio.lean (via LTS Wiki)
-- Portions of Sky's CARatiosFC/Local.lean as ported by @senamakel.
-- https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/tree/eabb6173b6271ce4b6ca91c92caab5adb5d44060
-- Changed imports and selected the prime-local and multiplicativity arguments.
-- The six exponentials proof is not included here.
/-
NOTICE of the original package (retained as required by Apache-2.0, section 4(d)):

ColossallyAbundantMaximizers (standalone package)
Copyright 2026 Sky (GitHub: ChironTheCentaur)

The original work in this package (CARatiosFC/, LeanClassics/, ColossallyAbundantMaximizers.lean, check.py,
AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

SixExponentials.lean and SixExponentials/Basic/*.lean are copied byte for byte from carlok/six-exponentials-lean,
commit b42d65be65fc4e4a7cea3ba965aabea8f1df8028, Copyright (c) 2026 Carlo Perassi, licensed under the Apache License,
Version 2.0 (see LICENSE.six-exponentials; provenance in vendor/SOURCE.txt, hashes in vendor/SHA256SUMS).

The definitions in CARatiosFC/Defs.lean and the statements of encard_colossallyAbundant_maximizers_le_four
(CARatiosFC/Maximizers.lean) and alaoglu_erdos_prime_or_semiprime_ratio (CARatiosFC/Ratio.lean) are copied verbatim
from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean, commit ea8e3e19),
Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/

open scoped ArithmeticFunction.sigma
open Real

namespace CARatiosFC

/-- `g ε n = σ(n) / n^(1+ε)`, the quantity in formal-conjectures' colossally abundant definitions. -/
noncomputable def gEps (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma gEps_one (ε : ℝ) : gEps ε 1 = 1 := by simp [gEps]

lemma gEps_mul_of_coprime (ε : ℝ) {m n : ℕ} (h : m.Coprime n) :
    gEps ε (m * n) = gEps ε m * gEps ε n := by
  unfold gEps
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

lemma gEps_pos (ε : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < gEps ε n := by
  unfold gEps
  have h1 : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn
  have h1' : (0 : ℝ) < σ 1 n := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have := Real.rpow_pos_of_pos hn' (1 + ε)
  positivity

/- ## One prime -/

/-- `σ(p^a)` as a real number. -/
noncomputable def sig (p a : ℕ) : ℝ := (σ 1 (p ^ a) : ℝ)

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = p * σ 1 (p ^ a) + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma sig_zero (p : ℕ) : sig p 0 = 1 := by simp [sig]

lemma sig_succ {p : ℕ} (hp : p.Prime) (a : ℕ) : sig p (a + 1) = p * sig p a + 1 := by
  unfold sig; rw [sigma_prime_pow_succ hp]; push_cast; ring

lemma sig_nonneg (p a : ℕ) : 0 ≤ sig p a := by unfold sig; positivity

lemma sig_ge {p : ℕ} (hp : p.Prime) : ∀ a : ℕ, (a : ℝ) + 1 ≤ sig p a
  | 0 => by simp [sig_zero]
  | a + 1 => by
    have ih := sig_ge hp a
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [sig_succ hp]; push_cast
    nlinarith [sig_nonneg p a]

lemma sig_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < sig p a := by
  have := sig_ge hp a; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith

lemma sig_strictMono {p : ℕ} (hp : p.Prime) : StrictMono (sig p) := by
  refine strictMono_nat_of_lt_succ fun a => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sig_succ hp]; nlinarith [sig_nonneg p a]

lemma gEps_prime_pow (ε : ℝ) (p a : ℕ) : gEps ε (p ^ a) = sig p a / ((p : ℝ) ^ (1 + ε)) ^ a := by
  unfold gEps sig
  push_cast
  rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]

/-- `c = p^(1+ε)` and `δ = c - p`. -/
noncomputable def delta (ε : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (1 + ε) - p

lemma delta_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) : 0 < delta ε p := by
  unfold delta
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (1 : ℝ) < 1 + ε by linarith)
  rw [Real.rpow_one] at this
  linarith

lemma gEps_succ_sub (ε : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    gEps ε (p ^ (a + 1)) - gEps ε (p ^ a) =
      (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) := by
  rw [gEps_prime_pow, gEps_prime_pow, sig_succ hp]
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  unfold delta
  field_simp
  ring

/-- The largest exponent at which `a ↦ g ε (p^a)` is still rising: `min {a | 1 ≤ δ σ(p^a)}`. -/
noncomputable def topExp (ε : ℝ) (p : ℕ) : ℕ := sInf {a : ℕ | 1 ≤ delta ε p * sig p a}

/-- `p` ties: two consecutive exponents both maximize `g ε (p^·)`. -/
def Tie (ε : ℝ) (p : ℕ) : Prop := delta ε p * sig p (topExp ε p) = 1

lemma topExp_set_nonempty {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    {a : ℕ | 1 ≤ delta ε p * sig p a}.Nonempty := by
  have hδ := delta_pos hε hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / delta ε p)
  refine ⟨n, ?_⟩
  have h1 : 1 < n * delta ε p := (div_lt_iff₀ hδ).mp hn
  have h2 := sig_ge hp n
  show 1 ≤ delta ε p * sig p n
  nlinarith

lemma one_le_topExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    1 ≤ delta ε p * sig p (topExp ε p) :=
  Nat.sInf_mem (topExp_set_nonempty hε hp)

lemma lt_one_of_lt_topExp {ε : ℝ} {p a : ℕ} (h : a < topExp ε p) : delta ε p * sig p a < 1 :=
  not_le.mp (Nat.notMem_of_lt_sInf h)

/-- Exponents maximizing `g ε (p^·)`. -/
def IsMaxExp (ε : ℝ) (p a : ℕ) : Prop := ∀ b : ℕ, gEps ε (p ^ b) ≤ gEps ε (p ^ a)

/-- Per-prime argmax: `{A}` or, exactly when `p` ties, `{A, A + 1}`. -/
theorem isMaxExp_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsMaxExp ε p a ↔ a = topExp ε p ∨ (Tie ε p ∧ a = topExp ε p + 1) := by
  set A := topExp ε p with hAdef
  set f : ℕ → ℝ := fun b => gEps ε (p ^ b) with hf
  have hδ := delta_pos hε hp
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hden : ∀ k : ℕ, 0 < ((p : ℝ) ^ (1 + ε)) ^ (k + 1) := fun k => pow_pos hc _
  have hdiff : ∀ k, f (k + 1) - f k = (1 - delta ε p * sig p k) / ((p : ℝ) ^ (1 + ε)) ^ (k + 1) :=
    fun k => gEps_succ_sub ε hp k
  have up : ∀ k, k < A → f k < f (k + 1) := by
    intro k hk
    have h1 := lt_one_of_lt_topExp hk
    have : 0 < f (k + 1) - f k := by rw [hdiff]; exact div_pos (by linarith) (hden k)
    linarith
  have down : ∀ k, A + 1 ≤ k → f (k + 1) < f k := by
    intro k hk
    have h1 := one_le_topExp hε hp
    have h2 : sig p A < sig p k := sig_strictMono hp (by omega)
    have h3 : 1 < delta ε p * sig p k := by nlinarith
    have : f (k + 1) - f k < 0 := by rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) (hden k)
    linarith
  have step_le : f (A + 1) ≤ f A := by
    have h1 := one_le_topExp hε hp
    have : f (A + 1) - f A ≤ 0 := by rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden A).le
    linarith
  have step_eq : f (A + 1) = f A ↔ Tie ε p := by
    have e := hdiff A
    constructor
    · intro h
      rw [h, sub_self] at e
      have := (div_eq_zero_iff.mp e.symm).resolve_right (hden A).ne'
      show delta ε p * sig p A = 1
      linarith
    · intro h
      have h' : delta ε p * sig p A = 1 := h
      rw [h', sub_self, zero_div, sub_eq_zero] at e
      exact e
  have up_chain : ∀ d b, b + d < A → f b < f (b + d + 1) := by
    intro d
    induction d with
    | zero => intro b hb; simpa using up b (by omega)
    | succ d ih =>
      intro b hb
      have h1 := ih b (by omega)
      have h2 := up (b + d + 1) (by omega)
      have e : b + (d + 1) + 1 = b + d + 1 + 1 := by ring
      rw [e]; linarith
  have below : ∀ b, b < A → f b < f A := by
    intro b hb
    have := up_chain (A - b - 1) b (by omega)
    have e : b + (A - b - 1) + 1 = A := by omega
    rwa [e] at this
  have down_chain : ∀ d, f (A + 1 + d + 1) < f (A + 1) := by
    intro d
    induction d with
    | zero => simpa using down (A + 1) le_rfl
    | succ d ih =>
      have h2 := down (A + 1 + d + 1) (by omega)
      have e : A + 1 + (d + 1) + 1 = A + 1 + d + 1 + 1 := by ring
      rw [e]; linarith
  have above : ∀ b, A + 1 < b → f b < f (A + 1) := by
    intro b hb
    have := down_chain (b - A - 2)
    have e : A + 1 + (b - A - 2) + 1 = b := by omega
    rwa [e] at this
  have hAmax : ∀ b, f b ≤ f A := by
    intro b
    rcases lt_trichotomy b A with h | h | h
    · exact (below b h).le
    · rw [h]
    · rcases Nat.lt_or_ge (A + 1) b with h' | h'
      · linarith [above b h']
      · have : b = A + 1 := by omega
        rw [this]; exact step_le
  constructor
  · intro hmax
    have hmax' : ∀ b, f b ≤ f a := hmax
    rcases lt_trichotomy a A with h | h | h
    · linarith [below a h, hmax' A]
    · exact Or.inl h
    · rcases Nat.lt_or_ge (A + 1) a with h' | h'
      · linarith [above a h', hmax' A]
      · have ha : a = A + 1 := by omega
        refine Or.inr ⟨step_eq.mp ?_, ha⟩
        rw [ha] at hmax'
        exact le_antisymm step_le (hmax' A)
  · rintro (h | ⟨ht, h⟩)
    · intro b; rw [h]; exact hAmax b
    · intro b
      show f b ≤ f a
      rw [h, step_eq.mpr ht]; exact hAmax b

lemma tie_delta {ε : ℝ} {p : ℕ} (ht : Tie ε p) : (p : ℝ) ^ (1 + ε) = p + 1 / sig p (topExp ε p) := by
  have h : delta ε p * sig p (topExp ε p) = 1 := ht
  unfold delta at h
  have hs : sig p (topExp ε p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  linarith

/-- A tie makes `p^ε` rational. -/
theorem tie_rpow_rat {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ∃ x : ℚ, (p : ℝ) ^ ε = x := by
  have h := tie_delta ht
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.rpow_add hp0, Real.rpow_one] at h
  refine ⟨((p : ℚ) + 1 / (σ 1 (p ^ topExp ε p) : ℚ)) / p, ?_⟩
  push_cast
  unfold sig at h
  field_simp
  linarith

/-- A tie forces `ε < 1`. -/
theorem tie_lt_one {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ε < 1 := by
  have h := tie_delta ht
  have hs1 : 1 ≤ sig p (topExp ε p) := by have := sig_ge hp (topExp ε p); have := Nat.cast_nonneg (α := ℝ) (topExp ε p); linarith
  have hinv : 1 / sig p (topExp ε p) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hlt : (p : ℝ) ^ (1 + ε) < (p : ℝ) ^ (2 : ℝ) := by
    rw [h, Real.rpow_two]; nlinarith
  have := (Real.rpow_lt_rpow_left_iff hp1).mp hlt
  linarith

lemma factorization_le_of {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → m.factorization p ≤ n.factorization p) : m ∣ n := by
  rw [← Nat.factorization_le_iff_dvd hm hn]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end CARatiosFC
