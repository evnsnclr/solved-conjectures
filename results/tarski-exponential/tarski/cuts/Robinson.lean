import Ultra
import Mathlib.ModelTheory.ElementaryMaps

/-! A Robinson test for a class closed under the required ultrapowers.
The hypothesis refers only to finite diagrams over an embedding. The
result concerns arbitrary formulas with parameters. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Classical
noncomputable section
namespace TarskiDC

abbrev RU (N : Type) := Ultrafilter.of (atTop : Filter (Finset N))
abbrev RUp (M N : Type) := (RU N).toFilter.Product fun _ : Finset N => M

def RClosed (C : ∀ (M : Type) [L.Structure M], Prop) : Prop :=
  ∀ (M N : Type) [L.Structure M], C M → C (RUp M N)

/-- Every finite piece of the larger diagram can be copied back, fixing
the part in the image. -/
def Copies {M N : Type} [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  ∀ s : Finset N, ∃ g : N → M,
      (∀ x, f x ∈ s → g (f x) = x) ∧
      (∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) ∧
      (∀ (n : ℕ) (a : L.Functions n) (v : Fin n → N), (∀ i, v i ∈ s) →
        Structure.funMap a v ∈ s → g (Structure.funMap a v) = Structure.funMap a (g ∘ v)) ∧
      (∀ (n : ℕ) (a : L.Relations n) (v : Fin n → N), (∀ i, v i ∈ s) →
        (Structure.RelMap a (g ∘ v) ↔ Structure.RelMap a v))

def Reflects (C : ∀ (M : Type) [L.Structure M], Prop) : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N], C M → C N → ∀ f : M ↪[L] N, Copies f

theorem rup_sent (M N : Type) [L.Structure M] (φ : L.Sentence) : RUp M N ⊨ φ ↔ M ⊨ φ := by
  have : Nonempty M := ⟨zeroR M⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const

def rdiag (M N : Type) [L.Structure M] : M ↪ₑ[L] RUp M N where
  toFun x := ((fun _ : Finset N => x) : RUp M N)
  map_formula' := by
    have : Nonempty M := ⟨zeroR M⟩
    intro n φ x
    exact (Ultraproduct.realize_formula_cast (M := fun _ : Finset N => M)
      (u := RU N) φ (fun i _ => x i)).trans Filter.eventually_const

variable {C : ∀ (M : Type) [L.Structure M], Prop}
variable {M N : Type} [L.Structure M] [L.Structure N]

private theorem ru_mem {A : Type} (x : A) : ∀ᶠ s in (RU A).toFilter, x ∈ s :=
  (Filter.eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)

private theorem ru_tuple {A : Type} {n : ℕ} (v : Fin n → A) :
    ∀ᶠ s in (RU A).toFilter, ∀ i, v i ∈ s :=
  Filter.eventually_all.mpr fun i => ru_mem (v i)

/-- The larger structure embeds into the ultrapower of the smaller one
over the diagonal copy of the smaller structure. -/
theorem Copies.back {f : M ↪[L] N} (hf : Copies f) :
    ∃ k : N ↪[L] RUp M N, k ∘ f = (rdiag M N : M → RUp M N) := by
  unfold Copies at hf
  choose g hg using hf
  let e : N → RUp M N := fun x => ((fun s : Finset N => g s x) : RUp M N)
  have hinj : Function.Injective e := by
    intro x y he
    have heq : ∀ᶠ s in (RU N).toFilter, g s x = g s y := Quotient.exact he
    apply (Filter.eventually_const (f := (RU N).toFilter)).mp
    filter_upwards [ru_mem x,ru_mem y,heq] with s hx hy he'
    exact (hg s).2.1 x hx y hy he'
  have hfun {n} (a : L.Functions n) (v : Fin n → N) :
      e (Structure.funMap a v) = Structure.funMap a (e ∘ v) := by
    refine Eq.trans ?_ (Ultraproduct.funMap_cast (M := fun _ : Finset N => M)
      (u := RU N) a (fun i s => g s (v i))).symm
    apply Quotient.sound
    filter_upwards [ru_tuple v, ru_mem (Structure.funMap a v)] with s hv hval
    exact (hg s).2.2.1 n a v hv hval
  have hrel {n} (a : L.Relations n) (v : Fin n → N) :
      Structure.RelMap a (e ∘ v) ↔ Structure.RelMap a v := by
    have hu := relMap_quotient_mk' (L := L)
      ((RU N).toFilter.productSetoid (fun _ : Finset N => M)) a (fun i s => g s (v i))
    refine hu.trans ((eventually_congr ?_).trans Filter.eventually_const)
    filter_upwards [ru_tuple v] with s hv
    exact (hg s).2.2.2 n a v hv
  refine ⟨⟨⟨e,hinj⟩,hfun,hrel⟩,?_⟩
  funext x
  apply Quotient.sound
  filter_upwards [ru_mem (f x)] with s hs
  exact (hg s).1 x hs

theorem Reflects.back (hr : Reflects C) (hm : C M) (hn : C N) (f : M ↪[L] N) :
    ∃ k : N ↪[L] RUp M N, k ∘ f = (rdiag M N : M → RUp M N) :=
  (hr M N hm hn f).back

/-- Bounded-formula induction. For a universal quantifier and an arbitrary
argument in the larger structure, the induction hypothesis applies again to
the embedding into the ultrapower. -/
theorem Reflects.realize (hr : Reflects C) (hc : RClosed C) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    ∀ {A B : Type} [L.Structure A] [L.Structure B], C A → C B →
      ∀ (f : A ↪[L] B) (v : α → A) (xs : Fin n → A),
        φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => intros; rfl
  | equal =>
    intro A B _ _ _ _ f v xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq f]
  | rel =>
    intro A B _ _ _ _ f v xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact f.map_rel _ _
  | imp _ _ ih ih' =>
    intro A B _ _ ha hb f v xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih ha hb f, ih' ha hb f]
  | all φ ih =>
    intro A B _ _ ha hb f v xs
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro h x
      rw [← ih ha hb f, Fin.comp_snoc]
      exact h (f x)
    · intro h y
      obtain ⟨k,hk⟩ := hr.back ha hb f
      have hh := ((rdiag A B).map_boundedFormula φ.all v xs).mpr h
      rw [BoundedFormula.realize_all] at hh
      refine (ih hb (hc A B ha) k (f ∘ v) (Fin.snoc (f ∘ xs) y)).mp ?_
      rw [Fin.comp_snoc, ← Function.comp_assoc, hk, ← Function.comp_assoc, hk]
      exact hh (k y)

def Reflects.elementary (hr : Reflects C) (hc : RClosed C)
    (hm : C M) (hn : C N) (f : M ↪[L] N) : M ↪ₑ[L] N where
  toFun := f
  map_formula' := by
    intro n φ x
    have h := hr.realize hc φ hm hn f x default
    rw [Unique.eq_default (f ∘ default)] at h
    exact h

theorem Reflects.equiv (hr : Reflects C) (hc : RClosed C)
    (hm : C M) (hn : C N) (f : M ↪[L] N) : M ≅[L] N :=
  (hr.elementary hc hm hn f).elementarilyEquivalent

#print axioms TarskiDC.Reflects.equiv
end TarskiDC
