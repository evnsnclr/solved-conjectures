import Fields
import Interpret
import Mathlib.ModelTheory.Definability

/-! Convert Mathlib's definability with parameters to the bounded formulas
in the supremum scheme. Only the finitely many parameters actually used
are put into the tuple. The last variable denotes the point under test. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

theorem definable_fiber {K : Type*} [L.Structure K] {s : Set K}
    (hs : (Set.univ : Set K).Definable₁ L s) :
    ∃ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (v : Fin n → K),
      ∀ x, φ.Realize Empty.elim (Fin.snoc v x) ↔ x ∈ s := by
  classical
  unfold Set.Definable₁ at hs
  obtain ⟨A, _, hA⟩ := Set.definable_iff_finitely_definable.mp hs
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  let n := Fintype.card A
  let e := Fintype.equivFin A
  let v : Fin n → K := fun i => (e.symm i).val
  let f : ↥(A : Set K) ⊕ Fin 1 → Fin (n+1) :=
    Sum.elim (fun a => (e a).castSucc) (fun _ => Fin.last n)
  refine ⟨n, BoundedFormula.relabel (n := n+1) (k := 0) Sum.inr (ψ.relabel f), v, ?_⟩
  intro x
  rw [Formula.realize_relabel_sumInr, Formula.realize_relabel]
  have hval : (Fin.snoc v x : Fin (n+1) → K) ∘ f =
      Sum.elim (fun a : ↥(A : Set K) => a.val) (fun _ : Fin 1 => x) := by
    funext i
    cases i <;> simp [f, v]
  rw [hval]
  exact (Set.ext_iff.mp hψ (fun _ => x)).symm

/-- Every nonempty, bounded-above unary set definable with parameters
in a model of the scheme has a least upper bound. -/
theorem definable_lub {K : Type} [L.Structure K] [Field K] [LinearOrder K]
    [IsOrderedRing K] (ha : Agrees K) (dc : DC K) {s : Set K}
    (hs : (Set.univ : Set K).Definable₁ L s) (hn : s.Nonempty) (hb : BddAbove s) :
    ∃ x, IsLUB s x := by
  obtain ⟨n, φ, v, hφ⟩ := definable_fiber hs
  have hp := dc n φ v
  simp only [SupProperty, hφ, ha.le] at hp
  obtain ⟨z, hz⟩ := hb
  obtain ⟨y, hy⟩ := hp hn ⟨z, fun _ hx => hz hx⟩
  exact ⟨y, fun _ hx => (hy y).1 _ hx, fun z hz => (hy z).2 fun _ hx => hz hx⟩

end TarskiDC
