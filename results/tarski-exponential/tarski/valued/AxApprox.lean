import AxRank
import AxTaylor

/-! An inequality for infinitesimal exponential pairs in rank one. -/

namespace TarskiAx
noncomputable section

variable {ι τ C K Γ : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ}

/- Infinitesimal integer combinations cannot be nonzero constants. -/
omit [CharZero C] [CharZero K] in
theorem no_integral_constant (H : Scale C v) {x : ι → K}
    (hx : ∀ i, v (x i) < 1)
    (hlin : ∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0)
    (m : ι → ℤ) (hm : ∃ c : C, ∑ i, (m i : K) * x i = algebraMap C K c) : m = 0 := by
  obtain ⟨c,hc⟩ := hm
  apply hlin
  simp only [zsmul_eq_mul, hc]
  suffices c = 0 by rw [this, map_zero]
  by_contra hn
  have h : v (∑ i, (m i : K) * x i) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (H.int_le (m i)) (show 0 ≤ v (x i) from zero_le)) (hx i)
  rw [hc, H.unit _ hn] at h
  exact h.false

omit [CharZero K] in
private theorem detect_columns (H : Scale C v)
    (t : τ → K) (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0)
    (g : τ → K)
    (h : ∀ (χ : Weight v) (δ : Γ), 0 < δ → ∃ d : Derivation C K K,
      (∀ j, Good χ d (t j)) ∧ v (∑ j, g j * d (t j)) < δ)
    (j : τ) : g j = 0 := by
  classical
  by_contra hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => v (g i * t i)) ⟨j, Finset.mem_univ _⟩
  have hp : 0 < v (g i * t i) :=
    (vpos v (mul_ne_zero hn (ht j))).trans_le (hi j (Finset.mem_univ j))
  obtain ⟨χ,hχ,hχ'⟩ := coordinate_weight H t ht hind i
  obtain ⟨d,hd,hd'⟩ := h χ _ hp
  have he : v (d (t i)) = v (t i) := by
    apply v.map_eq_of_sub_lt
    simpa only [hχ, one_mul] using hd i (ht i)
  have hgi : v (g i * d (t i)) = v (g i * t i) := by rw [map_mul,he,← map_mul]
  have hsum : v (∑ j, g j * d (t j)) = v (g i * d (t i)) := by
    apply v.map_sum_eq_of_lt (Finset.mem_univ i)
    intro k hk
    have hki : k ≠ i := by simpa using hk
    have he' : v (d (t k)) < v (t k) := by
      simpa only [hχ' k hki, zero_mul, sub_zero] using hd k (ht k)
    rw [hgi]
    rcases eq_or_ne (g k) 0 with hk|hk
    · rw [hk,zero_mul,map_zero]; exact hp
    apply lt_of_lt_of_le _ (hi k (Finset.mem_univ k))
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_left he' (vpos v hk)
  exact hd'.ne (hsum.trans hgi)

/-- The finite Euler approximation property implies the full rank-one
inequality. No uniform Euler derivation on the valued field is required. -/
theorem rank_of_approx (H : Scale C v) (hE : ∀ χ : Weight v, Approx C χ)
    (x y : ι → K) (t : τ → K)
    (hx : ∀ i, v (x i) < 1)
    (hy : ∀ i, v (y i) = 1)
    (htaylor : ∀ i (n : ℕ), v (y i - ∑ k ∈ Finset.range (n+1),
      x i ^ k / (k.factorial : K)) ≤ v (x i) ^ (n+1))
    (hlin : ∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0)
    (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0) :
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K := by
  classical
  apply trdeg_of_separate x y t (fun i => vne v ((hy i).trans_ne one_ne_zero))
    (no_integral_constant H hx hlin)
  · intro z c hz
    have h (a : C) (ha : v (z - algebraMap C K a) ≠ 1) : algebraMap C K a = z := by
      let w := z - algebraMap C K a
      by_contra hn
      have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
      obtain ⟨χ,hχ⟩ := detecting_weight H w hw ha
      obtain ⟨d,hd,hb⟩ := small_disc H (hE χ) x y hx hy htaylor c (vpos v hw) {w}
      have he : v (d w) = v w := by
        apply v.map_eq_of_sub_lt
        simpa only [hχ,one_mul] using hd w (by simp) hw
      rw [show d w = d z by simp [w], hz] at he
      exact hb.ne he
    by_cases hu : v z = 1
    · obtain ⟨a,ha⟩ := H.residue z hu.le
      exact ⟨a, h a ha.ne⟩
    exact ⟨0, h 0 (by simpa)⟩
  · intro g c hg
    apply detect_columns H t ht hind g
    intro χ δ hδ
    obtain ⟨d,hd,hb⟩ := small_disc H (hE χ) x y hx hy htaylor c hδ (Finset.univ.image t)
    exact ⟨d, fun j => hd _ (by simp), by rw [hg]; exact hb⟩

end
end TarskiAx

#print axioms TarskiAx.rank_of_approx
