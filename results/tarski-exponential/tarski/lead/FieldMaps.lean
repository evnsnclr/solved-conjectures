import Fields

/-! Relating the first-order embeddings and finite diagrams to the ordinary
operations of ordered exponential fields. Both theories use this language. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC
variable {M N : Type}

private theorem comp0 (f : M → N) (v : Fin 0 → M) :
    f ∘ v = (Fin.elim0 : Fin 0 → N) := Subsingleton.elim _ _
private theorem comp1 (f : M → N) (v : Fin 1 → M) : f ∘ v = ![f (v 0)] := by
  funext i; fin_cases i; rfl
private theorem comp2 (f : M → N) (v : Fin 2 → M) : f ∘ v = ![f (v 0), f (v 1)] := by
  funext i; fin_cases i <;> rfl

variable [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [Field N] [LinearOrder N]

theorem to_ring (a : Agrees M) (b : Agrees N) (f : M ↪[L] N) :
    ∃ g : M →+* N, (∀ x, g x = f x) ∧ StrictMono g ∧ ∀ x, g (E x) = E (g x) := by
  let g : M →+* N := {
    toFun := f
    map_zero' := by
      rw [← a.zero,zeroR,f.map_fun,comp0]
      exact b.zero
    map_one' := by
      rw [← a.one,oneR,f.map_fun,comp0]
      exact b.one
    map_add' := fun x y => by
      rw [← a.add,plus,f.map_fun,comp2]
      exact b.add _ _
    map_mul' := fun x y => by
      rw [← a.mul,times,f.map_fun,comp2]
      exact b.mul _ _ }
  refine ⟨g,fun x => rfl,?_,?_⟩
  · intro x y h
    have hf := f.map_rel rLe ![y,x]
    rw [comp2] at hf
    have he : f y ≤ f x ↔ y ≤ x := (b.le _ _).symm.trans (hf.trans (a.le _ _))
    exact lt_of_not_ge fun hn => h.not_ge (he.mp hn)
  · intro x
    change f (E x) = E (f x)
    rw [E,f.map_fun,comp1]
    rfl

theorem from_partial (a : Agrees M) (b : Agrees N) (s : Finset N) (g : N → M)
    (h0 : ∀ z ∈ s, z = 0 → g z = 0)
    (h1 : ∀ z ∈ s, z = 1 → g z = 1)
    (ha : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x+y → g z = g x + g y)
    (hn : ∀ x ∈ s, ∀ z ∈ s, z = -x → g z = -g x)
    (hm : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x*y → g z = g x * g y)
    (ho : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ↔ g x ≤ g y)
    (he : ∀ x ∈ s, ∀ z ∈ s, z = E x → g z = E (g x)) :
    (∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) ∧
    (∀ (n : ℕ) (u : L.Functions n) (v : Fin n → N), (∀ i, v i ∈ s) →
      Structure.funMap u v ∈ s → g (Structure.funMap u v) = Structure.funMap u (g ∘ v)) ∧
    (∀ (n : ℕ) (u : L.Relations n) (v : Fin n → N), (∀ i, v i ∈ s) →
      (Structure.RelMap u (g ∘ v) ↔ Structure.RelMap u v)) := by
  have h0v (v : Fin 0 → N) : v = Fin.elim0 := Subsingleton.elim _ _
  have h1v (v : Fin 1 → N) : v = ![v 0] := comp1 id v
  have h2v (v : Fin 2 → N) : v = ![v 0,v 1] := comp2 id v
  refine ⟨fun x hx y hy h => le_antisymm ((ho x hx y hy).mpr h.le) ((ho y hy x hx).mpr h.ge),?_,?_⟩
  · intro n u v hv hs
    rcases u with u | (u | u)
    · cases u
      · rw [comp2]
        exact (ha _ (hv 0) _ (hv 1) _ hs ((congrArg (Structure.funMap fAdd) (h2v v)).trans
          (b.add _ _))).trans (a.add _ _).symm
      · rw [comp2]
        exact (hm _ (hv 0) _ (hv 1) _ hs ((congrArg (Structure.funMap fMul) (h2v v)).trans
          (b.mul _ _))).trans (a.mul _ _).symm
      · rw [comp1]
        exact (hn _ (hv 0) _ hs ((congrArg (Structure.funMap fNeg) (h1v v)).trans
          (b.neg _))).trans (a.neg _).symm
      · rw [comp0]
        exact (h0 _ hs ((congrArg (Structure.funMap fZero) (h0v v)).trans b.zero)).trans a.zero.symm
      · rw [comp0]
        exact (h1 _ hs ((congrArg (Structure.funMap fOne) (h0v v)).trans b.one)).trans a.one.symm
    · cases u
      rw [comp1]
      exact he _ (hv 0) _ hs (congrArg (Structure.funMap fExp) (h1v v))
    · exact Empty.elim u
  · intro n u v hv
    rcases u with u | (u | u)
    · exact Empty.elim u
    · exact Empty.elim u
    · cases u
      rw [comp2]
      exact (a.le _ _).trans ((ho _ (hv 0) _ (hv 1)).symm.trans ((b.le _ _).symm.trans
        (iff_of_eq (congrArg (Structure.RelMap rLe) (h2v v).symm))))
end TarskiDC
