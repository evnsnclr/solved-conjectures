import Definition

/-!
# A common exponent on the odd domain

The support lemma below is @Gallium71's proof from
https://github.com/lefttosolve2/open-math-agents/pull/33999, copied from
`results/ramanujan-oeis-a000705/lean/OEIS/Reduction.lean` in this repository.
The application adapts the logarithm argument there to σ and the indices
`i ≥ 1` representing `2*i+1`. Thus index 1 represents 3. No maximum over
a domain containing 1 or any even number is used.
-/

namespace OddCA

open OMA.S_oeis_a110464 CARatiosFC

/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)

private noncomputable def coord (i : ℕ) : ℝ := Real.log ((2 * i + 1 : ℕ) : ℝ)

private noncomputable def height (i : ℕ) : ℝ :=
  Real.log (ArithmeticFunction.sigma 1 (2 * i + 1) : ℝ) - coord i

private lemma logScore (i : ℕ) (e : ℝ) :
    Real.log (gEps e (2 * i + 1)) = height i - e * coord i := by
  have h : 0 < ((2 * i + 1 : ℕ) : ℝ) := by positivity
  have hs : (0 : ℝ) < ArithmeticFunction.sigma 1 (2 * i + 1) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 (2 * i + 1) (by omega)
  unfold gEps height coord
  rw [Real.log_div hs.ne' (Real.rpow_pos_of_pos h (1 + e)).ne', Real.log_rpow h]
  ring

private lemma indexed (i : ℕ) (e : ℝ) :
    (∀ k : ℕ, Odd k → 1 < k → gEps e k ≤ gEps e (2 * i + 1)) ↔
      ∀ j : ℕ, 1 ≤ j → height j - e * coord j ≤ height i - e * coord i := by
  have h (j : ℕ) : gEps e (2 * j + 1) ≤ gEps e (2 * i + 1) ↔
      height j - e * coord j ≤ height i - e * coord i := by
    rw [← Real.log_le_log_iff (gEps_pos e (n := 2 * j + 1) (by omega))
      (gEps_pos e (n := 2 * i + 1) (by omega)), logScore, logScore]
  constructor
  · exact fun hmax j hj => (h j).mp (hmax _ ⟨j, rfl⟩ (by omega))
  · rintro hmax _ ⟨j, rfl⟩ hj
    exact (h j).mpr (hmax j (by omega))

/-- Two consecutive odd maximizers share a positive exponent, retaining all ties. -/
theorem shared {m n : ℕ} (hm : OddlyCA m) (hn : OddlyCA n) (hmn : m < n)
    (gap : ∀ j : ℕ, m < j → j < n → ¬ OddlyCA j) :
    ∃ e : ℝ, 0 < e ∧
      (∀ k : ℕ, Odd k → 1 < k → gEps e k ≤ gEps e m) ∧
      (∀ k : ℕ, Odd k → 1 < k → gEps e k ≤ gEps e n) := by
  obtain ⟨⟨a, rfl⟩, ha, α, hα, hma⟩ := hm
  obtain ⟨⟨b, rfl⟩, hb, β, hβ, hnb⟩ := hn
  have hcoord (i j : ℕ) (_ : 1 ≤ i) (hij : i < j) : coord i < coord j := by
    unfold coord
    exact Real.log_lt_log (by positivity)
      (by exact_mod_cast (show 2 * i + 1 < 2 * j + 1 by omega))
  have hgap (j : ℕ) (haj : a < j) (hjb : j < b) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        height k - t * coord k ≤ height j - t * coord j) := by
    rintro ⟨t, ht, hmax⟩
    exact gap (2 * j + 1) (by omega) (by omega)
      ⟨⟨j, rfl⟩, by omega, t, ht, (indexed j t).mpr hmax⟩
  obtain ⟨e, he, hma', hnb'⟩ := adjacent_common_support height coord hcoord
    (m := a) (n := b) (by omega) (by omega) (by omega)
    ⟨α, hα, (indexed a α).mp hma⟩ ⟨β, hβ, (indexed b β).mp hnb⟩ hgap
  exact ⟨e, he, (indexed a e).mpr hma', (indexed b e).mpr hnb'⟩

end OddCA
