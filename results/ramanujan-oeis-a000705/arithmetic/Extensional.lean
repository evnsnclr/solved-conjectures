import OEIS.Definition
import OEIS.Domain
import OEIS.Reduction

/-!
Private correspondence diagnostic. Only the score definition, the sequence
domain, @Gallium71's reduction and their Mathlib dependencies are imported.
The two original propositions are restated below. No instance of the prime
ratio conjecture is needed to prove their respective equivalences.
-/

namespace OEIS705.Extensional

open OMA.S_oeis_a000705

/-- Enumerate exactly the positive divisors using an interval and remainders. -/
def count (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => n % d = 0)).card

/-- Weak comparison. Equality lets either number qualify. -/
def AtLeast (t : ℝ) (n k : ℕ) : Prop :=
  (count k : ℝ) * Real.exp (Real.log n * t) ≤
  (count n : ℝ) * Real.exp (Real.log k * t)

/-- The same lower cutoff is used for n itself and for every competitor. -/
def Wins (cut : ℕ) (t : ℝ) (n : ℕ) : Prop :=
  cut < n ∧ ∀ k : ℕ, cut < k → AtLeast t n k

def Best (cut n : ℕ) : Prop := ∃ t : ℝ, 0 < t ∧ Wins cut t n

/-- Each endpoint and each intervening candidate is free to use its own exponent. -/
def Adjacent (cut m n : ℕ) : Prop :=
  Best cut m ∧ Best cut n ∧ m < n ∧ ¬ ∃ j ∈ Finset.Ioo m n, Best cut j

def Ratio (m n : ℕ) : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧ n = m * p

def Problem (cut : ℕ) : Prop := ∀ m n : ℕ, Adjacent cut m n → Ratio m n

/-- The pinned @Dugongue proposition, including 1 on both sides. -/
def Pinned : Prop :=
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m

/-- The separate literal A002201 domain, excluding 1 on both sides. -/
def Entry : Prop :=
  ∀ m n : ℕ, Member m → Member n → m < n → (∀ k, m < k → k < n → ¬ Member k) →
    ∃ p : ℕ, p.Prime ∧ n = p * m

theorem r1_type : (type_of% @OMA.R_oeis_a000705_R1.main) =
    (OMA.R_oeis_a000705_R1.H1 → OMA.R_oeis_a000705_R1.H2 → Pinned) := rfl

theorem count_eq (n : ℕ) : count n = n.divisors.card := by
  have hh : (Finset.Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨hd, hle⟩, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      have hn := Nat.pos_of_ne_zero hne
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h⟩
  unfold count
  rw [hh]

noncomputable def value (t : ℝ) (n : ℕ) : ℝ :=
  (n.divisors.card : ℝ) / (n : ℝ) ^ t

theorem compare_iff {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (t : ℝ) :
    AtLeast t n k ↔ value t k ≤ value t n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold AtLeast value
  rw [count_eq, count_eq, div_le_div_iff₀ (Real.rpow_pos_of_pos hk' t)
    (Real.rpow_pos_of_pos hn' t), Real.rpow_def_of_pos hk', Real.rpow_def_of_pos hn']

theorem tie_iff {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (t : ℝ) :
    AtLeast t n k ∧ AtLeast t k n ↔ value t n = value t k := by
  rw [compare_iff hn hk, compare_iff hk hn]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem wins_iff (cut : ℕ) (t : ℝ) (n : ℕ) :
    Wins cut t n ↔ cut < n ∧ ∀ k : ℕ, cut < k → value t k ≤ value t n := by
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun k hk =>
      (compare_iff (Nat.zero_le cut |>.trans_lt hn) (Nat.zero_le cut |>.trans_lt hk) t).mp
        (h k hk)⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun k hk =>
      (compare_iff (Nat.zero_le cut |>.trans_lt hn) (Nat.zero_le cut |>.trans_lt hk) t).mpr
        (h k hk)⟩

/-- If a competitor ties a winner at a fixed exponent it is also a winner. -/
theorem keep_ties {cut n k : ℕ} {t : ℝ} (hn : Wins cut t n) (hk : cut < k)
    (he : AtLeast t k n) : Wins cut t k := by
  obtain ⟨hn', h⟩ := (wins_iff cut t n).mp hn
  have hnk := (compare_iff (Nat.zero_le cut |>.trans_lt hk)
    (Nat.zero_le cut |>.trans_lt hn') t).mp he
  exact (wins_iff cut t k).mpr ⟨hk, fun i hi => (h i hi).trans hnk⟩

theorem best_iff (cut n : ℕ) :
    Best cut n ↔ cut < n ∧ ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, cut < k → value t k ≤ value t n := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨hn, hh⟩ := (wins_iff cut t n).mp h
    exact ⟨hn, t, ht, hh⟩
  · rintro ⟨hn, t, ht, hh⟩
    exact ⟨t, ht, (wins_iff cut t n).mpr ⟨hn, hh⟩⟩

theorem pinned_member (n : ℕ) : IsSHC n ↔ Best 0 n := (best_iff 0 n).symm

theorem entry_member (n : ℕ) : Member n ↔ Best 1 n := (best_iff 1 n).symm

theorem adjacency {S : ℕ → Prop} {cut : ℕ} (h : ∀ j, S j ↔ Best cut j) (m n : ℕ) :
    Adjacent cut m n ↔ S m ∧ S n ∧ m < n ∧ ∀ j, m < j → j < n → ¬ S j := by
  constructor
  · rintro ⟨hm, hn, hlt, hgap⟩
    exact ⟨(h m).mpr hm, (h n).mpr hn, hlt,
      fun j hj hj' hs => hgap ⟨j, Finset.mem_Ioo.mpr ⟨hj, hj'⟩, (h j).mp hs⟩⟩
  · rintro ⟨hm, hn, hlt, hgap⟩
    refine ⟨(h m).mp hm, (h n).mp hn, hlt, ?_⟩
    rintro ⟨j, hj, hb⟩
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ioo.mp hj
    exact hgap j hj₁ hj₂ ((h j).mpr hb)

theorem ratio_iff (m n : ℕ) : Ratio m n ↔ ∃ p : ℕ, p.Prime ∧ n = p * m := by
  constructor
  · rintro ⟨p, h2, hd, he⟩
    exact ⟨p, Nat.prime_def.mpr ⟨h2, hd⟩, he.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨h2, hd⟩ := Nat.prime_def.mp hp
    exact ⟨p, h2, hd, he.trans (Nat.mul_comm _ _)⟩

theorem transport {S : ℕ → Prop} {cut : ℕ} (h : ∀ j, S j ↔ Best cut j) :
    (∀ m n : ℕ, S m → S n → m < n → (∀ k, m < k → k < n → ¬ S k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m) ↔ Problem cut := by
  constructor
  · intro hh m n hadj
    obtain ⟨hm, hn, hlt, hgap⟩ := (adjacency h m n).mp hadj
    exact (ratio_iff m n).mpr (hh m n hm hn hlt hgap)
  · intro hh m n hm hn hlt hgap
    exact (ratio_iff m n).mp (hh m n ((adjacency h m n).mpr ⟨hm, hn, hlt, hgap⟩))

theorem pinned : Pinned ↔ Problem 0 := transport pinned_member

theorem entry : Entry ↔ Problem 1 := transport entry_member

/-- Direct test of @Gallium71's R1 lemma at every positive rational exponent.
The numerator is positive, so its natural absolute value casts back exactly. -/
theorem rational {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (x : ℚ) (hx : 0 < x)
    (hpa : (p : ℝ) ^ (x : ℝ) = ((a : ℝ) + 1) / (a : ℝ)) :
    (q : ℝ) ^ (x : ℝ) ≠ ((b : ℝ) + 1) / (b : ℝ) := by
  have hu := Rat.num_pos.mpr hx
  have hr : 0 < x.num.natAbs := Int.natAbs_pos.mpr hu.ne'
  have hcast : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hu.le
  have hreal : (x : ℝ) = (x.num.natAbs : ℝ) / (x.den : ℝ) := by
    rw [Rat.cast_def]
    have hnum : (x.num : ℝ) = (x.num.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hcast.symm
    rw [hnum]
  rw [hreal] at hpa ⊢
  exact OMA.R_oeis_a000705_R1.no_rational_threshold_collision hp hq hpq ha hb hr x.den_pos hpa

/-- At exponent one the equality for 2 and a = 1 occurs, with no second prime. -/
theorem edge :
    (2 : ℝ) ^ (1 : ℝ) = ((1 : ℝ) + 1) / 1 ∧
    ∀ q b : ℕ, q.Prime → 2 ≠ q → 0 < b →
      (q : ℝ) ^ (1 : ℝ) ≠ ((b : ℝ) + 1) / (b : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro q b hq hneq hb
  have h := rational (a := 1) Nat.prime_two hq hneq Nat.one_pos hb 1 (by norm_num) (by norm_num)
  simpa only [Rat.cast_one] using h

/-- Single replay handle for the diagnostic. -/
theorem bundle :
    (type_of% @r1_type) ∧ (type_of% @pinned) ∧ (type_of% @entry) ∧
    (type_of% @tie_iff) ∧ (type_of% @keep_ties) ∧ (type_of% @rational) ∧ (type_of% @edge) :=
  ⟨r1_type, pinned, entry, @tie_iff, @keep_ties, @rational, edge⟩

#print axioms r1_type
#print axioms pinned
#print axioms entry
#print axioms tie_iff
#print axioms keep_ties
#print axioms rational
#print axioms edge
#print axioms bundle

end OEIS705.Extensional
