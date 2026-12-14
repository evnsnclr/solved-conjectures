import Difference
import RegularReal

/-!
# First-order estimate for Newton's map in a residue class

Lift the inverse Jacobian at a real regular root entry by entry. For any two
points of the corresponding residue class, their Newton updates differ by an
infinitesimal multiple of any positive bound on the original distance. This
uses normalized differences in Difference.lean instead of differentiability
over a non-Archimedean field.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial ArchimedeanClass
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

/-- Finiteness together with a prescribed standard part. -/
def FinVal (x : K) (a : ℝ) : Prop := 0 ≤ mk x ∧ stdPart x = a

namespace FinVal
variable {x y : K} {a b : ℝ}

theorem add (hx : FinVal x a) (hy : FinVal y b) : FinVal (x+y) (a+b) :=
  ⟨(le_min hx.1 hy.1).trans (min_le_mk_add _ _), by rw [stdPart_add hx.1 hy.1, hx.2, hy.2]⟩

theorem sub (hx : FinVal x a) (hy : FinVal y b) : FinVal (x-y) (a-b) :=
  ⟨(le_min hx.1 hy.1).trans (min_le_mk_sub _ _), by rw [stdPart_sub hx.1 hy.1, hx.2, hy.2]⟩

theorem mul (hx : FinVal x a) (hy : FinVal y b) : FinVal (x*y) (a*b) :=
  ⟨add_nonneg hx.1 hy.1, by rw [stdPart_mul hx.1 hy.1, hx.2, hy.2]⟩

theorem absolute (hx : FinVal x a) : FinVal |x| |a| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (hx.2 ▸ stdPart_nonneg h)]
    exact hx
  · rw [abs_of_nonpos h, abs_of_nonpos (hx.2 ▸ stdPart_nonpos h)]
    exact ⟨by rw [mk_neg]; exact hx.1, by rw [stdPart_neg,hx.2]⟩

theorem sum {ι : Type} (s : Finset ι) {x : ι → K} {a : ι → ℝ}
    (hx : ∀ i, FinVal (x i) (a i)) : FinVal (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FinVal]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hx i).add ih

theorem exp {e : K → K} (hx : FinVal x a) (hE : TarskiDC.ExpLaws e) :
    FinVal (e x) (Real.exp a) := ⟨hE.finite hx.1, by rw [hE.standard hx.1, hx.2]⟩

theorem half_bound (hx : FinVal x 0) : |x| ≤ 1/2 := by
  by_contra! h
  have hh : FinVal (1/2 : K) (1/2) := by
    simp [FinVal]
  have hle := stdPart_monotoneOn hh.1 hx.absolute.1 h.le
  rw [hh.2, hx.absolute.2, abs_zero] at hle
  norm_num at hle

theorem squeeze {r : K} (hr : FinVal r 0) (h : |x| ≤ r) : FinVal x 0 := by
  have hx : 0 ≤ mk x :=
    (le_min (show 0 ≤ mk (-r) by rw [mk_neg]; exact hr.1) hr.1).trans
      (min_le_mk_of_le_of_le (abs_le.mp h).1 (abs_le.mp h).2)
  have hx' : FinVal x (stdPart x) := ⟨hx,rfl⟩
  have hs := stdPart_monotoneOn hx'.absolute.1 hr.1 h
  rw [hx'.absolute.2,hr.2] at hs
  exact ⟨hx,abs_nonpos_iff.mp hs⟩

theorem eval {ι : Type} {z : ι → K} {a : ι → ℝ} (hz : ∀ i, FinVal (z i) (a i))
    (p : MvPolynomial ι ℚ) : FinVal (aeval z p) (aeval a p) := by
  let w : ι → boundedAlgebra K := fun i ↦ ⟨z i,(hz i).1⟩
  have he : (boundedAlgebra K).val (aeval w p) = aeval z p :=
    comp_aeval_apply w (boundedAlgebra K).val p
  exact ⟨by rw [← he]; exact (aeval w p).property, by
    rw [stdPart_aeval z (fun i ↦ (hz i).1), show stdPart ∘ z = a from funext fun i ↦ (hz i).2]⟩

end FinVal

namespace Newton

variable {e : K → K} {g : Fin l → Fin n} {a : Coordinates n l → ℝ}

/-- Lift the complete graph from its argument coordinates. -/
theorem graph_val (hE : TarskiDC.ExpLaws e)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) {x : Fin n → K}
    (hx : ∀ j, FinVal (x j) (a (.inl j))) : ∀ i, FinVal (graph e g x i) (a i) := by
  rintro (j|i)
  · exact hx j
  · rw [hexp]
    exact (hx (g i)).exp hE

theorem graph_change (hE : TarskiDC.ExpLaws e)
    {x y : Fin n → K} {d : K} (hd : 0 < d) (hxy : ∀ j, |x j - y j| ≤ d)
    (hx : ∀ i, FinVal (graph e g x i) (a i))
    (hy : ∀ i, FinVal (graph e g y i) (a i)) :
    ∀ i, 0 ≤ mk ((graph e g x i - graph e g y i) / d) := by
  have hf (j) : 0 ≤ mk ((x j - y j) / d) := by
    have hb : |(x j - y j) / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact hxy j
    exact (le_min (show 0 ≤ mk (-1:K) by simp) (show 0 ≤ mk (1:K) by simp)).trans
      (min_le_mk_of_le_of_le (abs_le.mp hb).1 (abs_le.mp hb).2)
  rintro (j|i)
  · exact hf j
  · let u := x (g i)
    let v := y (g i)
    have h₁ : e v * ((u-v)/d) ≤ (e u - e v)/d := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (exp_lower hE _ _) hd.le
    have h₂ : (e u - e v)/d ≤ e u * ((u-v)/d) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [exp_lower hE v u]) hd.le
    have hl : 0 ≤ mk (e v * ((u-v)/d)) := add_nonneg (hy (.inr i)).1 (hf (g i))
    have hu : 0 ≤ mk (e u * ((u-v)/d)) := add_nonneg (hx (.inr i)).1 (hf (g i))
    exact (le_min hl hu).trans (min_le_mk_of_le_of_le h₁ h₂)

theorem system_change (hE : TarskiDC.ExpLaws e)
    (P : Equations n l) (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    {x y : Fin n → K} {d : K} (hd : 0 < d) (hxy : ∀ j, |x j - y j| ≤ d)
    (hx : ∀ j, FinVal (x j) (a (.inl j))) (hy : ∀ j, FinVal (y j) (a (.inl j)))
    (k : Fin n) :
    FinVal ((system e g P x k - system e g P y k) / d)
      ((expJac g P a).mulVec (fun j ↦ stdPart ((x j - y j)/d)) k) := by
  let z := graph e g x
  let w := graph e g y
  have hz := graph_val hE hexp hx
  have hw := graph_val hE hexp hy
  have hst : stdPart ∘ z = a := funext fun i ↦ (hz i).2
  have he : stdPart ∘ w = stdPart ∘ z := (funext fun i ↦ (hw i).2).trans hst.symm
  have hf := graph_change hE hd hxy hz hw
  have hh := fd_poly z w d (fun i ↦ (hz i).1) (fun i ↦ (hw i).1) he hf (P k)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have he' (i : Fin l) : stdPart ((z (.inr i) - w (.inr i))/d) =
      a (.inr i) * stdPart ((x (g i) - y (g i))/d) := by
    rw [← (hz (.inr i)).2]
    exact fd_exp hE hd (hz (.inr i)).1 (hw (.inr i)).1 (congrFun he (.inr i))
      (hf (.inl (g i))) (hf (.inr i))
  rw [hst, Fintype.sum_sum_type]
  simp only [he', Matrix.mulVec, dotProduct, expJac, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [z, w, graph, ite_mul, mul_assoc]

end Newton
end TarskiLift
