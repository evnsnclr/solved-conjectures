import BuchiHeight
import BuchiFinish

/-!
# One homogeneous equation for all exceptional pairs

Add the finitely many small linear coefficients, and every possible zero
coordinate, to the exceptional locus. This gives non-density at length 27.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial

private abbrev Form := MvPolynomial (Fin 3) ℚ
private def line (t : ℤ) : Form := X 1 - C (t : ℚ) * X 0
private def test (i : Mark) : Form :=
  X 2 + C (i.val : ℚ) * X 1 + C ((i.val : ℚ)^2) * X 0

private lemma line_ne (t : ℤ) : line t ≠ 0 := by
  intro h
  have := congrArg (eval ![(0:ℚ),1,0]) h
  simp [line] at this

private lemma test_ne (i : Mark) : test i ≠ 0 := by
  intro h
  have := congrArg (eval ![(0:ℚ),0,1]) h
  simp [test] at this

private lemma test_eval (i : Mark) (b c : ℤ) :
    eval ![1,(b : ℚ),(c : ℚ)] (test i) = point b c (mark i) := by
  simp [test,point,val,mark]

private lemma absorb {d : ℕ} {P : Form} (B : ℝ) (hP : P ≠ 0) (hd : P.IsHomogeneous d)
    (bound : ∀ b c : ℤ, (∀ r, point b c r ≠ 0) →
      (∀ i, IsSquare (val b c (mark i))) →
      eval ![1,(b : ℚ),(c : ℚ)] P ≠ 0 → ‖b‖ ≤ B) :
    ∃ (D : ℕ) (Q : Form), Q ≠ 0 ∧ Q.IsHomogeneous D ∧
      ∀ b c : ℤ, (∀ i, IsSquare (val b c (mark i))) →
        eval ![1,(b : ℚ),(c : ℚ)] Q = 0 := by
  classical
  let s := (isCompact_closedBall (0 : ℤ) (max B 0)).finite_of_discrete.toFinset
  have hs (z : ℤ) (hz : ‖z‖ ≤ max B 0) : z ∈ s := by
    simpa [s,Metric.mem_closedBall] using hz
  have h₁ := IsHomogeneous.prod s line (fun _ => 1)
    (fun t _ => (isHomogeneous_X ℚ 1).sub (isHomogeneous_C_mul_X _ _))
  have h₂ := IsHomogeneous.prod Finset.univ test (fun _ => 1)
    (fun i _ => ((isHomogeneous_X ℚ 2).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _))
  refine ⟨_,_,mul_ne_zero (mul_ne_zero hP
    (Finset.prod_ne_zero_iff.mpr fun t _ => line_ne t))
    (Finset.prod_ne_zero_iff.mpr fun i _ => test_ne i), (hd.mul h₁).mul h₂,?_⟩
  intro b c sq
  by_contra he
  rw [map_mul, map_mul, map_prod, map_prod] at he
  have ht := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he)
  have hp := left_ne_zero_of_mul (left_ne_zero_of_mul he)
  have hl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul he))
  have hb : b ∉ s := by
    intro h
    exact hl b h (by simp [line])
  apply hb
  refine hs b ((bound b c ?_ sq hp).trans (le_max_left _ _))
  rintro (_ | (_ | i))
  · simp [point,val]
  · have hn : b ≠ 0 := fun h => hb (h.symm ▸ hs 0 (by simp))
    simpa [point,val] using hn
  · change point b c (mark i) ≠ 0
    rw [← test_eval]
    exact ht i (Finset.mem_univ i)

theorem equation {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1,2 * (x : ℚ),(x : ℚ)^2 + (a : ℚ)] P = 0 := by
  obtain ⟨_,_,B,hP,hd,h⟩ := height_bound forms
  obtain ⟨D,Q,hQ,hD,hq⟩ := absorb B hP hd h
  refine ⟨D,Q,hQ,hD,?_⟩
  intro x a ha
  have sq (i : Mark) : IsSquare (val (2*x) (x^2+a) (mark i)) := by
    rw [show val (2*x) (x^2+a) (mark i) = (x + i.val)^2 + a by
      simp only [val, mark]; ring]
    exact ha.2 i.val (Finset.mem_range.mpr i.isLt)
  simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_pow] using hq _ _ sq

end
end Buchi.Forms
