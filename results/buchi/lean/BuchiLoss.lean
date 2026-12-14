import BuchiForms

/-!
# Losses at a place

The interpolation coefficients form a fixed finite set. Outside a finite set
of places their absolute values are all at most 1. Even at the remaining
places we only lose a constant independent of the pair of integers.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real

private abbrev Index := Coord × Mark × Mark × Mark × Fin 3
private def entry (x : Index) := factors x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private lemma fixed_coefficients :
    ∃ g : Place ℚ → ℝ, Gauge.Light g ∧ (∀ v, 0 ≤ g v) ∧
      ∀ v r i j k l, v.abv (factors r i j k l) ≤ exp (g v) := by
  obtain ⟨g, hg, hpos, h⟩ := Gauge.exists_light_bound
    (fun x : Index => Gauge.light_log (P := Place ℚ) (entry x))
  refine ⟨g, hg, hpos, fun v r i j k l => ?_⟩
  exact (le_exp_log _).trans (exp_le_exp.mpr (h v (r,i,j,k,l)))

private lemma third_loss :
    ∃ e : Place ℚ → ℝ, Gauge.Light e ∧ (∀ v, 0 ≤ e v) ∧
    ∀ b c : ℤ, (∀ r, point b c r ≠ 0) → ∀ v : Place ℚ,
      (Finset.univ.filter fun i : Mark => e v < lam (point b c) v (mark i)).card ≤ 2 := by
  classical
  obtain ⟨g, hg, hpos, hg'⟩ := fixed_coefficients
  let E := log (Fintype.card (Fin 3))
  have hE : 0 ≤ E := log_nonneg (by norm_num)
  refine ⟨_, (Gauge.light_arch E).add hg, fun v =>
    add_nonneg (Gauge.arch_nonneg v hE) (hpos v), ?_⟩
  intro b c hn v
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp h
  let a := point b c
  let t (l : Fin 3) := mark (triple i j k l)
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
    (fun l => v.abv (a (t l))) Finset.univ_nonempty
  have high : Gauge.arch v E + g v < lam a v (t u) := by
    fin_cases u
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2
    · exact (Finset.mem_filter.mp hk).2
  obtain ⟨r, hr⟩ := v.exists_eq_abvMax (Set.finite_range a)
  have hbound : v.abvMax a ≤ exp (Gauge.arch v E + g v) * v.abv (a (t u)) := by
    rw [← hr, exp_add, mul_assoc]
    change v.abv (point b c r) ≤ _
    rw [recover r b c hij hik hjk]
    apply (Gauge.isSeminorm_abv v).sum_bound' (mul_nonneg (exp_pos _).le (v.abv.nonneg _))
    intro l
    rw [Gauge.abv_place, map_mul]
    exact mul_le_mul (hg' v r i j k l) (hu l (Finset.mem_univ l)) (v.abv.nonneg _) (exp_pos _).le
  have hp : 0 < v.abvMax a := (v.abv.pos (hn r)).trans_eq hr
  have hl := Gauge.log_le_of_le_exp_mul hp hbound
  exact high.not_ge (sub_le_iff_le_add'.mpr hl)

/-- After paying a fixed local error only the two largest losses matter. -/
theorem loss_estimate :
    ∃ e : Place ℚ → ℝ, Gauge.Light e ∧
    ∀ b c : ℤ, (∀ r, point b c r ≠ 0) → ∀ (v : Place ℚ) (m : Mark),
      (∀ i, lam (point b c) v (mark i) ≤ lam (point b c) v (mark m)) →
      ∑ i : Mark, lam (point b c) v (mark i) ≤
        2 * lam (point b c) v (mark m) + e v := by
  classical
  obtain ⟨g,hg,hpos,h⟩ := third_loss
  refine ⟨_, hg.const_mul 27, ?_⟩
  intro b c hn v m hm
  let f (i : Mark) := lam (point b c) v (mark i)
  let s := Finset.univ.filter fun i => g v < f i
  have hc : (s.card : ℝ) ≤ 2 := by exact_mod_cast h b c hn v
  have lo : 0 ≤ f m := lam_nonneg hn _ _
  calc
    ∑ i, f i ≤ ∑ i, ((if i ∈ s then f m else 0) + g v) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (hm i).trans (le_add_of_nonneg_right (hpos v))
      · rename_i hi
        simpa [s] using hi
    _ = (s.card : ℝ) * f m + 27 * g v := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [Mark]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc lo) le_rfl

end
end Buchi.Forms
