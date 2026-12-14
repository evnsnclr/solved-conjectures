import BuchiLoss
import BuchiRadical
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# A uniform height bound outside one proper hypersurface

The only deep input to this module is the linear forms bound. We apply it
over ℚ to coordinates containing 1. The field cost is therefore a constant.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial

private lemma mean_lower :
    ∃ D : ℝ, ∀ b c : ℤ, (∀ r, point b c r ≠ 0) →
      (∀ i, IsSquare (val b c (mark i))) →
      ∃ sel : Place ℚ → Mark,
        27 * projectiveHeight (point b c) + 4 * radical (point b c) ≤
          4 * Gauge.mean (fun v => ∑ j, lam (point b c) v (frame (sel v) j)) + D := by
  classical
  obtain ⟨e,he,hl⟩ := loss_estimate
  refine ⟨Gauge.mean e, ?_⟩
  intro b c hn sq
  let a := point b c
  choose sel _ hsel using fun v : Place ℚ =>
    Finset.exists_max_image Finset.univ (fun i => lam a v (mark i)) Finset.univ_nonempty
  have hrad : Gauge.HasMean (localRad a) (radical a) :=
    ⟨localRad_fin hn, (radical_eq_mean a).symm⟩
  have hsum : Gauge.HasMean (fun v => ∑ i : Mark, lam a v (mark i))
      (27 * projectiveHeight a) := by
    simpa [Mark] using Gauge.hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a (mark i))
  refine ⟨sel, (hsum.add (hrad.const_mul 4)).le
    (((light_sum_lam a (fun v => frame (sel v))).hasMean.const_mul 4).add he.hasMean) ?_⟩
  intro v
  have hm (i : Mark) := hsel v i (Finset.mem_univ i)
  have lr := charge_radical hn sq v (sel v) hm
  have ls := hl b c hn v (sel v) hm
  rw [Fin.sum_univ_three]
  change _ ≤ 4 * (lam a v none + lam a v (some none) + lam a v (mark (sel v))) + _
  dsimp only [a] at *
  linarith only [lr,ls,lam_nonneg hn v none]

private lemma b_le {b c : ℤ} {H : ℝ} (h : projectiveHeight (point b c) ≤ H) :
    ‖b‖ ≤ Real.exp H := by
  unfold point at h
  rw [projectiveHeight_intCast_of_one ℚ (Set.finite_range (val b c)) none rfl] at h
  exact (le_ciSup (Set.finite_range (fun r => ‖val b c r‖)).bddAbove (some none)).trans
    ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr h))

/-- All sufficiently large linear coefficients force the exceptional equation
when the entries are nonzero. The bound and equation are fixed first. -/
theorem height_bound {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ) (B : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ b c : ℤ, (∀ r, point b c r ≠ 0) →
      (∀ i, IsSquare (val b c (mark i))) →
      eval ![1,(b : ℚ),(c : ℚ)] P ≠ 0 → ‖b‖ ≤ B := by
  classical
  obtain ⟨_, bound⟩ := forms (Fin 3) Mark
  obtain ⟨P,hP,hd,h⟩ := bound Coord frame 0 change 26100 (by norm_num)
  obtain ⟨C, upper⟩ := h 1 (by norm_num)
  obtain ⟨D, lower⟩ := mean_lower
  refine ⟨_,P,Real.exp ((4 * (C * cost 1 ℚ) + D) / 11),hP,hd,?_⟩
  intro b c hn sq hp
  obtain ⟨s,hs⟩ := lower b c hn sq
  have he : aeval (point b c ∘ frame 0) P ≠ 0 := by
    rw [base, aeval_eq_eval]
    exact hp
  have hu := upper ℚ (point b c) he hn (relation b c) s
  have hf : factor (Fin 3) Coord 26100 = 4 := by
    norm_num [factor, Coord, Mark]
  rw [hf] at hu
  apply b_le (c := c)
  linarith only [hs,hu]

end
end Buchi.Forms
