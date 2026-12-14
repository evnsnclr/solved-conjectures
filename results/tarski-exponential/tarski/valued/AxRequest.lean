import AxControl
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-! Finite Euler requests. Every derivation takes values in the ambient field.
In particular no step requires an Euler derivation on the whole base field. -/

namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

def Feasible (C : Type) [Field C] [Algebra C K] (χ : Weight v) (S : Set K) : Prop :=
  ∀ T : Finset K, (T : Set K) ⊆ S → ∃ d : Derivation C K K, ∀ z ∈ T, Good χ d z

def Request (χ : Weight v) (S : Set K) (P : Derivation C K K → Prop) : Prop :=
  ∃ T : Finset K, (T : Set K) ⊆ S ∧ ∀ d, (∀ z ∈ T, Good χ d z) → P d

def Gets (C : Type) [Field C] [Algebra C K] (χ : Weight v) (S : Set K) (x : K) : Prop :=
  Request χ S (fun d : Derivation C K K => Good χ d x)

variable {χ : Weight v} {S U : Set K} {P Q : Derivation C K K → Prop} {x y : K}

lemma Request.pure (h : ∀ d, P d) : Request χ S P :=
  ⟨∅, by simp, fun d _ => h d⟩

lemma Request.imp (h : Request χ S P) (h' : ∀ d, P d → Q d) : Request χ S Q := by
  obtain ⟨T,hT,hh⟩ := h
  exact ⟨T,hT,fun d hd => h' d (hh d hd)⟩

lemma Request.and (h : Request χ S P) (h' : Request χ S Q) :
    Request χ S (fun d => P d ∧ Q d) := by
  classical
  obtain ⟨T,hT,hh⟩ := h
  obtain ⟨U,hU,hh'⟩ := h'
  exact ⟨T ∪ U, by simpa using Set.union_subset hT hU, fun d hd =>
    ⟨hh d (fun _ hz => hd _ (Finset.mem_union_left _ hz)),
      hh' d (fun _ hz => hd _ (Finset.mem_union_right _ hz))⟩⟩

lemma Request.all {ι : Type*} (t : Finset ι) (P : ι → Derivation C K K → Prop)
    (h : ∀ i ∈ t, Request χ S (P i)) : Request χ S (fun d => ∀ i ∈ t, P i d) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .pure (by simp)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

lemma Gets.mem (hx : x ∈ S) : Gets C χ S x :=
  ⟨{x}, by simpa, fun _ hd => hd _ (by simp)⟩

lemma Gets.mul (h : Gets C χ S x) (h' : Gets C χ S y) : Gets C χ S (x*y) :=
  (Request.and h h').imp fun _ hh => hh.1.mul hh.2

lemma Gets.div (h : Gets C χ S x) (h' : Gets C χ S y) : Gets C χ S (x/y) :=
  (Request.and h h').imp fun _ hh => hh.1.div hh.2

lemma Gets.pow (h : Gets C χ S x) (n : ℕ) : Gets C χ S (x^n) :=
  Request.imp h fun _ hh => hh.pow n

lemma Gets.neg (h : Gets C χ S x) : Gets C χ S (-x) :=
  Request.imp h fun _ hh => hh.neg

lemma Feasible.transfer (h : Feasible C χ S) (g : ∀ z ∈ U, Gets C χ S z) :
    Feasible C χ U := by
  intro T hT
  obtain ⟨V,hV,hh⟩ := Request.all T (fun z (d : Derivation C K K) => Good χ d z)
    (fun z hz => g z (hT hz))
  obtain ⟨d,hd⟩ := h V hV
  exact ⟨d, hh d hd⟩

def SaturatedEuler (χ : Weight v) (A : IntermediateField C K) : Prop :=
  Maximal (fun L : IntermediateField C K => Feasible C χ (L : Set K)) A

theorem exists_saturated (H : Scale C v) (χ : Weight v) :
    ∃ A : IntermediateField C K, SaturatedEuler χ A := by
  let F := {L : IntermediateField C K | Feasible C χ (L : Set K)}
  have hb : ⊥ ∈ F := by
    intro T hT
    refine ⟨0, ?_⟩
    intro z hz
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp (hT hz)
    exact Good.constant H _
  suffices ∃ A : IntermediateField C K, ⊥ ≤ A ∧ Maximal (· ∈ F) A by
    exact this.imp fun _ h => h.2
  apply zorn_le_nonempty₀ F _ ⊥ hb
  intro c hF hC B hB
  let f (L : c) := L.val
  have hdir : Directed (· ≤ ·) f := hC.directedOn.directed_val
  have : Nonempty c := ⟨⟨B,hB⟩⟩
  refine ⟨iSup f, ?_, fun A hA => le_iSup f (⟨A,hA⟩ : c)⟩
  intro T hT
  rw [coe_iSup_of_directed hdir] at hT
  have hd : Directed (· ⊆ ·) (fun L => (f L : Set K)) := hdir
  obtain ⟨L,hL⟩ := hd.exists_mem_subset_of_finset_subset_biUnion hT
  exact hF L.property T hL

variable {A : IntermediateField C K}

lemma SaturatedEuler.base (h : SaturatedEuler χ A) : Feasible C χ (A : Set K) := h.1

lemma SaturatedEuler.by_adjoin (h : SaturatedEuler χ A) (hS : Feasible C χ S)
    (hg : ∀ z ∈ A⟮x⟯, Gets C χ S z) : x ∈ A := by
  let L := (A⟮x⟯).restrictScalars C
  have hL : Feasible C χ (L : Set K) := hS.transfer hg
  have hAL : A ≤ L := fun z hz => (A⟮x⟯).algebraMap_mem (⟨z,hz⟩ : A)
  exact h.2 hL hAL (mem_adjoin_simple_self A x)

lemma SaturatedEuler.by_poly (h : SaturatedEuler χ A) (hS : Feasible C χ S)
    (hg : ∀ p : A[X], Gets C χ S (aeval x p)) : x ∈ A := by
  apply h.by_adjoin hS
  intro z hz
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff A z).mp hz
  exact (hg p).div (hg q)

end TarskiAx
