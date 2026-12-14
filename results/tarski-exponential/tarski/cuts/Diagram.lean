import Ultra

/-! Finite pieces of the atomic diagram of the real exponential field
can be combined in an ultrapower over the finite subsets of the reals.
The choice of partial maps need not be coherent under inclusion. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
noncomputable section
namespace TarskiDC

def Partial (K : Type) [Field K] [LinearOrder K] (e : K → K) (s : Set ℝ) (f : ℝ → K) : Prop :=
  (∀ z ∈ s, z = 0 → f z = 0) ∧
  (∀ z ∈ s, z = 1 → f z = 1) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x+y → f z = f x + f y) ∧
  (∀ x ∈ s, ∀ z ∈ s, z = -x → f z = -f x) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x*y → f z = f x * f y) ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≤ y ↔ f x ≤ f y) ∧
  (∀ x ∈ s, ∀ z ∈ s, z = Real.exp x → f z = e (f x))

namespace FiniteDiagram

abbrev Idx := Finset ℝ
abbrev V := Ultrafilter.of (atTop : Filter Idx)
abbrev DProd (K : Type) := V.toFilter.Product fun _ : Idx => K
def cl {K : Type} (f : Idx → K) : DProd K := (f : DProd K)

theorem large (x : ℝ) : ∀ᶠ s : Idx in V.toFilter, x ∈ s :=
  (Filter.eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)

theorem eq_cl {K : Type} {f g : Idx → K} (h : ∀ᶠ i in V.toFilter, f i = g i) :
    cl f = cl g := Quotient.sound h

theorem sent (K : Type) [L.Structure K] (φ : L.Sentence) : DProd K ⊨ φ ↔ K ⊨ φ := by
  have : Nonempty K := ⟨zeroR K⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const

variable {K : Type} [L.Structure K]

theorem d_le (f g : Idx → K) :
    leR (cl f) (cl g) ↔ ∀ᶠ i in V.toFilter, leR (f i) (g i) := by
  have h := relMap_quotient_mk' (L := L) (V.toFilter.productSetoid (fun _ : Idx => K))
    rLe (![f,g] : Fin 2 → Idx → K)
  have hl : (fun j => cl ((![f,g] : Fin 2 → Idx → K) j)) = ![cl f,cl g] := by
    funext j; fin_cases j <;> rfl
  have hr (i : Idx) : (fun j => (![f,g] : Fin 2 → Idx → K) j i) = ![f i,g i] := by
    funext j; fin_cases j <;> rfl
  unfold leR
  rw [← hl]
  refine h.trans ?_
  exact eventually_congr (Eventually.of_forall fun i => by rw [hr])

theorem d_fun {n : ℕ} (p : L.Functions n) (x : Fin n → Idx → K) :
    Structure.funMap (L := L) p (fun i => cl (x i)) =
    cl (fun s => Structure.funMap (L := L) p (fun i => x i s)) :=
  Ultraproduct.funMap_cast (M := fun _ : Idx => K) (u := V) p x

theorem d_fun0 (p : L.Functions 0) :
    Structure.funMap (L := L) p (Fin.elim0 : Fin 0 → DProd K) =
    cl (fun _ => Structure.funMap (L := L) p (Fin.elim0 : Fin 0 → K)) := by
  let x : Fin 0 → Idx → K := Fin.elim0
  have hl : (fun i => cl (x i)) = Fin.elim0 := Subsingleton.elim _ _
  have hr (s : Idx) : (fun i => x i s) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [hl,hr] using d_fun p x

theorem d_fun1 (p : L.Functions 1) (f : Idx → K) :
    Structure.funMap (L := L) p ![cl f] = cl (fun s => Structure.funMap (L := L) p ![f s]) := by
  let x : Fin 1 → Idx → K := ![f]
  have hl : (fun i => cl (x i)) = ![cl f] := by funext j; fin_cases j; rfl
  have hr (s : Idx) : (fun i => x i s) = ![f s] := by funext j; fin_cases j; rfl
  simpa only [hl,hr] using d_fun p x

theorem d_fun2 (p : L.Functions 2) (f g : Idx → K) :
    Structure.funMap (L := L) p ![cl f,cl g] =
    cl (fun s => Structure.funMap (L := L) p ![f s,g s]) := by
  let x : Fin 2 → Idx → K := ![f,g]
  have hl : (fun i => cl (x i)) = ![cl f,cl g] := by funext j; fin_cases j <;> rfl
  have hr (s : Idx) : (fun i => x i s) = ![f s,g s] := by funext j; fin_cases j <;> rfl
  simpa only [hl,hr] using d_fun p x

end FiniteDiagram

open FiniteDiagram in
theorem diagram {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (a : Agrees K) (h : K ⊨ dcTheory)
    (part : ∀ s : Finset ℝ, ∃ f : ℝ → K, Partial K E ↑s f) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Field N) (_ : LinearOrder N) (_ : IsOrderedRing N),
      Agrees N ∧ ExpLaws (E : N → N) ∧ DC N ∧ (K ≅[L] N) ∧ ∃ f : ℝ → N, Partial N E Set.univ f := by
  choose F hF using part
  have hu : DProd K ⊨ dcTheory := Theory.model_iff _ |>.mpr fun φ hφ =>
    (sent K φ).mpr ((Theory.model_iff _).mp h φ hφ)
  obtain ⟨g,p,j,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have heq : K ≅[L] DProd K := elementarilyEquivalent_iff.mpr fun φ => (sent K φ).symm
  let f : ℝ → Idx → K := fun x s => F s x
  refine ⟨DProd K, inferInstance, g, p, j, b, hE, ((dc_model_iff _).mp hu).2, heq,
    (fun x => cl (f x)), ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z _ hz
    rw [← b.zero]
    unfold zeroR
    rw [d_fun0]
    apply eq_cl
    filter_upwards [large z] with s hs
    exact ((hF s).1 z hs hz).trans a.zero.symm
  · intro z _ hz
    rw [← b.one]
    unfold oneR
    rw [d_fun0]
    apply eq_cl
    filter_upwards [large z] with s hs
    exact ((hF s).2.1 z hs hz).trans a.one.symm
  · intro x _ y _ z _ hz
    rw [← b.add]
    unfold plus
    rw [d_fun2]
    apply eq_cl
    filter_upwards [large x,large y,large z] with s hx hy hz'
    exact ((hF s).2.2.1 x hx y hy z hz' hz).trans (a.add _ _).symm
  · intro x _ z _ hz
    rw [← b.neg,d_fun1]
    apply eq_cl
    filter_upwards [large x,large z] with s hx hz'
    exact ((hF s).2.2.2.1 x hx z hz' hz).trans (a.neg _).symm
  · intro x _ y _ z _ hz
    rw [← b.mul]
    unfold times
    rw [d_fun2]
    apply eq_cl
    filter_upwards [large x,large y,large z] with s hx hy hz'
    exact ((hF s).2.2.2.2.1 x hx y hy z hz' hz).trans (a.mul _ _).symm
  · intro x _ y _
    rw [← b.le,d_le]
    have hc : (∀ᶠ _s in V.toFilter, x ≤ y) ↔ x ≤ y := Filter.eventually_const
    refine hc.symm.trans (eventually_congr ?_)
    filter_upwards [large x,large y] with s hx hy
    exact ((hF s).2.2.2.2.2.1 x hx y hy).trans (a.le _ _).symm
  · intro x _ z _ hz
    unfold E
    rw [d_fun1]
    apply eq_cl
    filter_upwards [large x,large z] with s hx hz'
    exact (hF s).2.2.2.2.2.2 x hx z hz' hz

#print axioms TarskiDC.diagram
end TarskiDC
