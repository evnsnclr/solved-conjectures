import RegularReal

/-!
# Concatenating regular real tuples

For two systems of exponential polynomials, rename the coordinates and their
exponentials into two disjoint blocks. The combined Jacobian becomes block
diagonal after applying the same permutation to rows and columns. This is the
directedness step used in Berarducci–Gallinaro, arXiv:2603.08365v3, Theorem 14.2.
Here the exponential is total and the argument list contains every coordinate.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial

def RegularTuple {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ P : Equations n n, (∀ k, aeval (graph Real.exp id x) (P k) = 0) ∧
    (expJac id P (graph Real.exp id x)).det ≠ 0

namespace RegularTuple

variable {n r : ℕ}

private theorem graph_comp (f : Fin n → Fin r) (z : Fin r → ℝ) :
    graph Real.exp id z ∘ Sum.map f f = graph Real.exp id (z ∘ f) := by
  funext a
  cases a <;> rfl

private def entry (x : Fin n → ℝ) (p : MvPolynomial (Coordinates n n) ℚ) (j : Fin n) : ℝ :=
  aeval (graph Real.exp id x) (pderiv (.inl j) p) +
    aeval (graph Real.exp id x) (pderiv (.inr j) p) * Real.exp (x j)

private theorem jac_entry (x : Fin n → ℝ) (P : Equations n n) (k j : Fin n) :
    expJac id P (graph Real.exp id x) k j = entry x (P k) j := by
  simp [expJac, entry, graph]

private theorem entry_rename {f : Fin n → Fin r} (hf : Function.Injective f)
    (z : Fin r → ℝ) (p : MvPolynomial (Coordinates n n) ℚ) (j : Fin n) :
    entry z (rename (Sum.map f f) p) (f j) = entry (z ∘ f) p j := by
  have h := hf.sumMap hf
  have h₁ : pderiv (.inl (f j)) (rename (Sum.map f f) p) =
      rename (Sum.map f f) (pderiv (.inl j) p) := pderiv_rename h (.inl j) p
  have h₂ : pderiv (.inr (f j)) (rename (Sum.map f f) p) =
      rename (Sum.map f f) (pderiv (.inr j) p) := pderiv_rename h (.inr j) p
  simp only [entry, h₁, h₂, aeval_rename, graph_comp, Function.comp_apply]

private theorem entry_other {f : Fin n → Fin r} {j : Fin r} (hj : ∀ i, f i ≠ j)
    (z : Fin r → ℝ) (p : MvPolynomial (Coordinates n n) ℚ) :
    entry z (rename (Sum.map f f) p) j = 0 := by
  have h₁ : pderiv (.inl j) (rename (Sum.map f f) p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ h
    cases i <;> simp [hj] at hi
  have h₂ : pderiv (.inr j) (rename (Sum.map f f) p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ h
    cases i <;> simp [hj] at hi
  simp [entry, h₁, h₂]

theorem join {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : RegularTuple x) (hy : RegularTuple y) :
    ∃ (z : Fin (n+m) → ℝ) (i : Fin n → Fin (n+m)) (j : Fin m → Fin (n+m)),
      RegularTuple z ∧ z ∘ i = x ∧ z ∘ j = y := by
  obtain ⟨P, hp, hP⟩ := hx
  obtain ⟨Q, hq, hQ⟩ := hy
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let i : Fin n → Fin (n+m) := e ∘ Sum.inl
  let j : Fin m → Fin (n+m) := e ∘ Sum.inr
  let z := Sum.elim x y ∘ e.symm
  let R : Equations (n+m) (n+m) :=
    Sum.elim (fun a => rename (Sum.map i i) (P a))
      (fun b => rename (Sum.map j j) (Q b)) ∘ e.symm
  have hi : Function.Injective i := e.injective.comp Sum.inl_injective
  have hj : Function.Injective j := e.injective.comp Sum.inr_injective
  have hij (a : Fin n) (b : Fin m) : i a ≠ j b := e.injective.ne Sum.inl_ne_inr
  have hzi : z ∘ i = x := by funext a; simp [z, i]
  have hzj : z ∘ j = y := by funext b; simp [z, j]
  have hRi (a : Fin n) : R (i a) = rename (Sum.map i i) (P a) := by simp [R, i]
  have hRj (b : Fin m) : R (j b) = rename (Sum.map j j) (Q b) := by simp [R, j]
  refine ⟨z, i, j, ⟨R, ?_, ?_⟩, hzi, hzj⟩
  · intro k
    obtain ⟨a | b, rfl⟩ := e.surjective k
    · change aeval _ (R (i a)) = _
      rw [hRi, aeval_rename, graph_comp, hzi, hp]
    · change aeval _ (R (j b)) = _
      rw [hRj, aeval_rename, graph_comp, hzj, hq]
  · have hblock : (expJac id R (graph Real.exp id z)).submatrix e e =
        Matrix.fromBlocks (expJac id P (graph Real.exp id x)) 0 0
          (expJac id Q (graph Real.exp id y)) := by
      ext a b
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          change expJac id R _ (i a) (i b) = expJac id P _ a b
          rw [jac_entry, hRi, entry_rename hi, hzi, jac_entry]
        | inr b =>
          change expJac id R _ (i a) (j b) = 0
          rw [jac_entry, hRi]
          exact entry_other (fun k => hij k b) _ _
      | inr a =>
        cases b with
        | inl b =>
          change expJac id R _ (j a) (i b) = 0
          rw [jac_entry, hRj]
          exact entry_other (fun k => (hij b k).symm) _ _
        | inr b =>
          change expJac id R _ (j a) (j b) = expJac id Q _ a b
          rw [jac_entry, hRj, entry_rename hj, hzj, jac_entry]
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hP hQ

end RegularTuple
end TarskiLift
