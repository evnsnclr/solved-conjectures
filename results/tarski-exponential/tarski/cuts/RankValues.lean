import RankMagnitude

/-!
An unbounded root adds an extra independent value. If the selected
exponential inputs are independent modulo the convex hull, the values
of their exponentials are independent. The slowest unbounded magnitude
from RankMagnitude supplies one additional generator. A mixed relation
would make an exponential of an unbounded element comparable to a power
of that magnitude up to a factor from the base field.
-/

noncomputable section
namespace TarskiDC.Rank
variable {M N ι : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] [Fintype ι] {e : N → N}

/-- A positive unbounded input dominates any polynomial scale built
from an element bounded by an integer multiple of that input. -/
theorem large_product (he : ExpLaws e) {u w : N} (hu : 1 < u)
    (hw : 0 < w) (hinf : ¬ Hull M w)
    (hscale : ∃ k : ℕ, u ≤ (k : N) * w) (z : ℤ) :
    ¬ Hull M (u ^ z * e w) := by
  rintro ⟨a, ha⟩
  obtain ⟨k, hk⟩ := hscale
  have hlarge (b : M) : algebraMap M N b < w :=
    lt_of_not_ge fun h => hinf ⟨b, by rw [abs_of_pos hw]; exact h⟩
  have hu0 := zero_lt_one.trans hu
  have hp := mul_pos (zpow_pos hu0 z) (he.pos w)
  rw [abs_of_pos hp] at ha
  have ha0 : 0 ≤ algebraMap M N a := hp.le.trans ha
  have hgt (l : ℕ) : algebraMap M N a * u ^ l < e w := by
    calc
      _ ≤ algebraMap M N a * ((k : N) * w) ^ l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hk _) ha0
      _ = algebraMap M N (a * (k : M)^l) * w^l := by
        rw [map_mul, map_pow, map_natCast, mul_pow, mul_assoc]
      _ < w * w^l := mul_lt_mul_of_pos_right (hlarge _) (pow_pos hw l)
      _ = w^(l+1) := (pow_succ' w l).symm
      _ < e w := he.growth (l+1) w (by
        have h := hlarge (↑(4 * (l+1)^2 : ℕ))
        rw [map_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
        exact h)
  cases z with
  | ofNat l =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at ha
    have hle : e w ≤ algebraMap M N a :=
      (le_mul_of_one_le_left (he.pos w).le (one_le_pow₀ hu.le)).trans ha
    exact (show algebraMap M N a < e w by simpa using hgt 0).not_ge hle
  | negSucc l =>
    rw [zpow_negSucc, mul_comm, ← div_eq_mul_inv] at ha
    exact (hgt (l+1)).not_ge ((div_le_iff₀ (pow_pos hu0 _)).mp ha)

/-- No nonzero integer power of an unbounded positive element is a unit
in the valuation ring. -/
theorem power_zero {u : N} (hu : 1 < u) (hinf : ¬ Hull M u) (z : ℤ)
    (h : Hull M (u^z)) (h' : Hull M (u^z)⁻¹) : z = 0 := by
  have hle (k : ℤ) (hk : Hull M (u^k)) : k ≤ 0 := by
    by_contra! hp
    have hlow : u ≤ u^k := by
      simpa using zpow_le_zpow_right₀ hu.le (show (1 : ℤ) ≤ k by omega)
    obtain ⟨a, ha⟩ := hk
    apply hinf
    refine ⟨a, ?_⟩
    rw [abs_of_pos (zero_lt_one.trans hu)]
    exact hlow.trans ((le_abs_self _).trans ha)
  exact le_antisymm (hle _ h) (neg_nonpos.mp (hle (-z) (by rw [zpow_neg]; exact h')))

theorem independent_values (he : ExpLaws e) {u : N} (hu : 1 < u) (hu' : ¬ Hull M u)
    {x : ι → N} (hx : ∀ c : ι → ℤ, Hull M (lin x c) → ∀ i, c i = 0)
    (hscale : ∀ c : ι → ℤ, ¬ Hull M (lin x c) → ∃ k : ℕ, u ≤ (k : N) * |lin x c|)
    (c : Option ι → ℤ) (h : Hull M (u ^ c none * ∏ i, e (x i) ^ c (some i)))
    (h' : Hull M (u ^ c none * ∏ i, e (x i) ^ c (some i))⁻¹) : ∀ j, c j = 0 := by
  let b : ι → ℤ := fun i => c (some i)
  rw [← exp_lin he x b] at h h'
  have hw : Hull M (lin x b) := by
    by_contra hinf
    obtain ⟨k, hk⟩ := hscale b hinf
    rcases lt_trichotomy 0 (lin x b) with hw|hw|hw
    · rw [abs_of_pos hw] at hk
      exact large_product he hu hw hinf ⟨k, hk⟩ _ h
    · apply hinf
      rw [← hw]
      exact hull_zero M N
    · rw [abs_of_neg hw] at hk
      have hn : ¬ Hull M (-lin x b) := mt hull_neg.mp hinf
      apply large_product he hu (neg_pos.mpr hw) hn ⟨k, hk⟩ (-c none)
      rwa [he.inverse, zpow_neg, ← mul_inv]
  have hb := hx b hw
  have hz : lin x b = 0 := by simp [lin, Fintype.linearCombination_apply, hb]
  rw [hz, he.zero, mul_one] at h h'
  rintro (_|i)
  · exact power_zero hu hu' _ h h'
  · exact hb i

/-- Produce a family of size |ι|+1 in K whose values are independent
over the rationals, expressed directly by the integer product test. -/
theorem extra_value (he : ExpLaws e) (K : IntermediateField M N)
    {z : N} (hz : z ∈ K) (hz' : ¬ Hull M z)
    {x : ι → N} (hx : ∀ i, x i ∈ K) (he' : ∀ i, e (x i) ∈ K)
    (hind : ∀ c : ι → ℤ, Hull M (lin x c) → ∀ i, c i = 0) :
    ∃ t : Option ι → N, (∀ j, t j ∈ K) ∧ (∀ j, t j ≠ 0) ∧
      ∀ c : Option ι → ℤ, Hull M (∏ j, t j ^ c j) →
        Hull M (∏ j, t j ^ c j)⁻¹ → ∀ j, c j = 0 := by
  obtain ⟨u, hmem, hu, hu', hscale⟩ := slow_element K hz hz' hx
  let t : Option ι → N := fun j => j.elim u (fun i => e (x i))
  refine ⟨t, ?_, ?_, ?_⟩
  · rintro (_|i)
    · exact hmem
    · exact he' i
  · rintro (_|i)
    · exact (zero_lt_one.trans hu).ne'
    · exact (he.pos _).ne'
  · intro c
    rw [Fintype.prod_option]
    exact independent_values he hu hu' hind hscale c

end TarskiDC.Rank

#print axioms TarskiDC.Rank.large_product
#print axioms TarskiDC.Rank.independent_values
#print axioms TarskiDC.Rank.extra_value
