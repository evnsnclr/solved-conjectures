import Content
import Triple
import Optimize

/-!
# Szpiro's discriminant bound

The full theorem below has the name and type of @LordMike's Left to Solve
statement (see NOTICE). Its abc input comes through `Szpiro.triple`.
The statement module and the independent reference are not imported.
-/

namespace Szpiro

open OMA.S_wp_szpiro_s_conjecture

/-- The largest absolute entry is the sum of the other two. No sign
assumption on c₄ or the discriminant is needed. -/
private theorem orientations (W : WeierstrassCurve ℤ) :
    W.c₄.natAbs ^ 3 + W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs ∨
    W.c₄.natAbs ^ 3 + 1728 * W.Δ.natAbs = W.c₆.natAbs ^ 2 ∨
    W.c₆.natAbs ^ 2 + 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
  have h (x y : ℤ) : x.natAbs + y.natAbs = (x - y).natAbs ∨
      x.natAbs + (x - y).natAbs = y.natAbs ∨
      y.natAbs + (x - y).natAbs = x.natAbs := by omega
  have hs := h (W.c₄ ^ 3) (W.c₆ ^ 2)
  rw [← W.c_relation, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hs
  exact hs

/-- Zero entries are excluded from positive abc. Here the whole third
entry is a common divisor and the local estimate alone suffices. -/
private theorem exceptional (ε : ℝ) (hε : 0 < ε) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hz : W.c₄.natAbs = 0 ∨ W.c₆.natAbs = 0) :
    (W.Δ.natAbs : ℝ) ≤ 6 ^ (22 : ℕ) * (N W : ℝ) ^ (6 + ε) := by
  have hd : 0 < W.Δ.natAbs := Int.natAbs_pos.mpr hΔ
  have hs := orientations W
  have hg : 1728 * W.Δ.natAbs ∣ 6 ^ 22 * N W ^ 5 := by
    apply content_dvd hΔ hmin (by positivity) _ _ dvd_rfl
    · rcases hz with h | h
      · simp [h]
      · rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
        exact dvd_of_eq (by omega)
    · rcases hz with h | h
      · rw [h, zero_pow (by decide : 3 ≠ 0)] at hs
        exact dvd_of_eq (by omega)
      · simp [h]
  have hn := N_pos W
  have hle : W.Δ.natAbs ≤ 6 ^ 22 * N W ^ 5 :=
    Nat.le_of_dvd (by positivity) ((dvd_mul_left _ _).trans hg)
  have hn' : (1 : ℝ) ≤ N W := Nat.one_le_cast.mpr hn
  calc
    (W.Δ.natAbs : ℝ) ≤ 6 ^ (22 : ℕ) * (N W : ℝ) ^ (5 : ℕ) := by exact_mod_cast hle
    _ ≤ 6 ^ (22 : ℕ) * (N W : ℝ) ^ (6 + ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith)

/-- Absorb the universal small-prime factor into the abc constant. -/
private theorem absorb {H R X Y n : ℕ} {K δ : ℝ}
    (hk : 0 < K) (hd : 0 < δ)
    (h : (H : ℝ) ≤ K * (R : ℝ) ^ (1 + δ))
    (hle : R ≤ 6 ^ 4 * (X * Y * n)) :
    (H : ℝ) ≤ (K * ((6 : ℝ) ^ (4 : ℕ)) ^ (1 + δ)) *
      ((X : ℝ) * Y * n) ^ (1 + δ) := by
  have hle' : (R : ℝ) ≤ (6 : ℝ) ^ (4 : ℕ) * ((X : ℝ) * Y * n) := by
    exact_mod_cast hle
  rw [mul_assoc K, ← Real.mul_rpow (by positivity) (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hle' (by positivity)) hk.le)

end Szpiro

namespace OMA.S_wp_szpiro_s_conjecture

open Szpiro

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * (N W : ℝ) ^ (6 + ε) := by
  intro ε hε
  obtain ⟨δ, hd, reduce⟩ := optimize ε hε
  obtain ⟨K, hk, abc⟩ := triple δ hd
  obtain ⟨C, hC, bound⟩ := reduce (K * ((6 : ℝ) ^ (4 : ℕ)) ^ (1 + δ)) (by positivity)
  refine ⟨max C (6 ^ (22 : ℕ)), hC.trans_le (le_max_left _ _), ?_⟩
  intro W hΔ hmin
  have hn := N_pos W
  have hn' : 0 ≤ (N W : ℝ) ^ (6 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hz : W.c₄.natAbs = 0 ∨ W.c₆.natAbs = 0
  · exact (exceptional ε hε W hΔ hmin hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hn')
  have hx : 0 < W.c₄.natAbs := Nat.pos_of_ne_zero (fun h => hz (.inl h))
  have hy : 0 < W.c₆.natAbs := Nat.pos_of_ne_zero (fun h => hz (.inr h))
  have hD : 0 < W.Δ.natAbs := Int.natAbs_pos.mpr hΔ
  let H := max (max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)) (1728 * W.Δ.natAbs)
  have h₁ : W.c₄.natAbs ^ 3 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : W.c₆.natAbs ^ 2 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : W.Δ.natAbs ≤ H := le_trans (by omega : W.Δ.natAbs ≤ 1728 * W.Δ.natAbs)
    (le_max_right _ _)
  obtain ⟨g, m, hg, ha, hb, hc, hm, h⟩ :=
    abc _ _ _ (by positivity) (by positivity) (by positivity) (orientations W)
  have hdiv := content_radical_dvd hΔ hmin hx hy hg ha hb hc hm
  have hH := absorb hk hd h (Nat.le_of_dvd (by positivity) hdiv)
  have hpos : 0 < H := hD.trans_le h₃
  have hbound := bound H W.c₄.natAbs W.c₆.natAbs (N W) (by positivity) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast h₁) (by exact_mod_cast h₂) hH
  exact (Nat.cast_le.mpr h₃).trans (hbound.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hn'))

end OMA.S_wp_szpiro_s_conjecture
