import PolynomialDiagram
import StandardLift
import Residue

/-! Over a copy of the real exponential field, a polynomial equation
has a real solution if and only if it has a solution with finite coordinates.
The hypothesis that arbitrary roots can be replaced by finite roots remains
separate. -/

noncomputable section
open TarskiLift MvPolynomial ArchimedeanClass
namespace TarskiDC

def BoundedRoots {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
    (d : N → N) (f : ℝ →+* N) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Coordinates n n) ℝ),
    (∃ x : Fin n → N, eval₂ f (graph d id x) p = 0) →
    ∃ x : Fin n → N, eval₂ f (graph d id x) p = 0 ∧ ∀ i, 0 ≤ mk (x i)

variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
  {d : N → N} {f : ℝ →+* N}

/-- Standard part of a finite polynomial evaluation with real parameters. -/
theorem stdPart_real_eval₂ {ι : Type} (hf : StrictMono f) (v : ι → N)
    (hv : ∀ i, 0 ≤ mk (v i)) (p : MvPolynomial ι ℝ) :
    0 ≤ mk (eval₂ f v p) ∧ stdPart (eval₂ f v p) = eval (stdPart ∘ v) p := by
  let F : ℝ →+*o N := { f with monotone' := hf.monotone }
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [eval₂_C, eval_C]
    exact ⟨mk_map_nonneg_of_archimedean F r, stdPart_map_real F r⟩
  | add p q hp hq =>
    rw [eval₂_add, map_add, stdPart_add hp.1 hq.1, hp.2, hq.2]
    exact ⟨(le_min hp.1 hq.1).trans (min_le_mk_add _ _), rfl⟩
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, map_mul, eval_X, stdPart_mul hp.1 (hv i), hp.2]
    exact ⟨add_nonneg hp.1 (hv i), rfl⟩

theorem boundedBack_iff (hd : ExpLaws d) (hf : StrictMono f)
    (he : ∀ x, f (Real.exp x) = d (f x)) :
    PolynomialBack Real.exp d f ↔ BoundedRoots d f := by
  constructor
  · intro h n p hx
    obtain ⟨y,hy⟩ := h n p hx
    let F : ℝ →+*o N := { f with monotone' := hf.monotone }
    refine ⟨f ∘ y, ?_, fun i => mk_map_nonneg_of_archimedean F (y i)⟩
    have hg : graph d id (f ∘ y) = f ∘ graph Real.exp id y := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (he (y j)).symm
    rw [hg, ← eval₂_comp, hy, map_zero]
  · intro h n p hx
    obtain ⟨x, hzero, hb⟩ := h n p hx
    have hv : ∀ i, 0 ≤ mk (graph d id x i) := by
      rintro (i|i)
      · exact hb i
      · exact hd.finite (hb i)
    have hg : stdPart ∘ graph d id x = graph Real.exp id (stdPart ∘ x) := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact hd.standard (hb j)
    refine ⟨stdPart ∘ x, ?_⟩
    rw [← hg, ← (stdPart_real_eval₂ hf _ hv p).2, hzero, stdPart_zero]

#print axioms TarskiDC.boundedBack_iff
end TarskiDC
