import Restricted
import Cuts
import DefTerms

/-!
# Definable completeness transfers to the restricted exponential

Each restricted function symbol has definable graph in the full language.
Composition handles terms, and projection handles the quantifiers of bounded
formulas. Finally we transfer the unary fibers used by the supremum scheme.
-/

noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC
namespace Restrict

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K]
variable {α : Type} {n : ℕ}

private abbrev Fn (f : (α → K) → K) := (Set.univ : Set K).DefinableFun L f
private abbrev MapD (f : (α → K) → Fin n → K) := (Set.univ : Set K).DefinableMap L f

private def symbol (g : L.Functions n) (x : Fin n → K) : K :=
  let e : K → K := E
  letI : L.Structure K := restricted K e
  Structure.funMap g x

private def term (t : L.Term α) (v : α → K) : K :=
  let e : K → K := E
  letI : L.Structure K := restricted K e
  t.realize v

/-- Interpret a bounded formula using the restricted exponential, retaining the
full structure in the surrounding context for the definability conclusion. -/
def realize (φ : L.BoundedFormula Empty n) (v : Fin n → K) : Prop :=
  let e : K → K := E
  letI : L.Structure K := restricted K e
  φ.Realize Empty.elim v

omit [Field K] [LinearOrder K] in
private theorem td_fn {f : (α → K) → K} (h : Defs.Td f) : Fn f :=
  h.definable_tupleGraph

omit [Field K] [LinearOrder K] in
private theorem map_snoc {g : (α → K) → Fin n → K} {y : (α → K) → K}
    (hg : MapD g) (hy : Fn y) :
    MapD (fun v => (Fin.snoc (g v) (y v) : Fin (n + 1) → K)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact hy
  · simp only [Fin.snoc_castSucc]
    exact hg j

variable [IsOrderedRing K] (ha : Agrees K)
include ha

private theorem symbol_def (g : L.Functions n) : Fn (symbol g : (Fin n → K) → K) := by
  rcases g with g | (g | g)
  · cases g
    · exact td_fn (Defs.add ha (Defs.var 0) (Defs.var 1))
    · exact td_fn (Defs.mul ha (Defs.var 0) (Defs.var 1))
    · exact td_fn (Defs.neg ha (Defs.var 0))
    · exact td_fn (Defs.const 0)
    · exact td_fn (Defs.const 1)
  · cases g
    have hp : Defs.D (fun v : Fin 1 → K => -1 < v 0 ∧ v 0 < 1) := by
      simp only [← not_le]
      exact Defs.conj (Defs.le ha (Defs.var 0) (Defs.const (-1 : K))).compl
        (Defs.le ha (Defs.const (1 : K)) (Defs.var 0)).compl
    exact Set.DefinableFun.ite (p := fun v : Fin 1 → K => -1 < v 0 ∧ v 0 < 1)
      (f := fun v => E (v 0)) (g := fun _ => (0 : K))
      hp (td_fn (Defs.exp (Defs.var 0))) (td_fn (Defs.const 0))
  · exact Empty.elim g

private theorem term_def (t : L.Term α) : Fn (term t : (α → K) → K) := by
  induction t with
  | var i => exact td_fn (Defs.var i)
  | func g ts ih =>
    exact Set.DefinableFun.comp (g := fun v : α → K => fun i => term (ts i) v)
      ih (symbol_def ha g)

private theorem atom_term (t : L.Term (Empty ⊕ Fin n)) :
    Fn (fun v : Fin n → K => term t (Sum.elim Empty.elim v)) := by
  refine Set.DefinableFun.comp (g := fun v : Fin n → K => Sum.elim Empty.elim v)
    ?_ (term_def ha t)
  rintro (i|i)
  · exact Empty.elim i
  · exact td_fn (Defs.var i)

/-- Every restricted bounded formula defines a set of tuples in the full model. -/
theorem formula_def (φ : L.BoundedFormula Empty n) :
    Defs.D (realize φ : (Fin n → K) → Prop) := by
  induction φ with
  | falsum => exact Set.definable_empty
  | equal t u => exact Set.DefinableFun.ofPred_eq (atom_term ha t) (atom_term ha u)
  | rel r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      exact Set.Definable.preimage_map
        (F := fun v => fun i => term (ts i) (Sum.elim Empty.elim v))
        (fun i => atom_term ha (ts i))
        (Defs.le ha (Defs.var (0 : Fin 2)) (Defs.var 1))
  | imp p q hp hq => exact Defs.impl hp hq
  | @all m φ ih =>
    have h : Defs.D (fun v : Fin m → K =>
        ∀ w : Fin 1 → K, realize φ (Fin.snoc v (w 0))) := by
      refine Defs.allVec (fun (v : Fin m → K) (w : Fin 1 → K) =>
        realize φ (Fin.snoc v (w 0))) ?_
      exact Set.Definable.preimage_map
        (map_snoc (g := fun a : Fin m ⊕ Fin 1 → K => a ∘ Sum.inl)
          (y := fun a => a (Sum.inr 0))
          (fun i => td_fn (Defs.var (Sum.inl i))) (td_fn (Defs.var (Sum.inr 0)))) ih
    convert h using 1
    ext v
    change (∀ x : K, realize φ (Fin.snoc v x)) ↔
      (∀ w : Fin 1 → K, realize φ (Fin.snoc v (w 0)))
    exact ⟨fun hv w => hv (w 0), fun hw x => hw (fun _ => x)⟩

/-- The tuple of parameters can be fixed arbitrarily in the full language. -/
theorem fiber_def (φ : L.BoundedFormula Empty (n+1)) (v : Fin n → K) :
    (Set.univ : Set K).Definable₁ L {x | realize φ (Fin.snoc v x)} :=
  Set.Definable.preimage_map
    (map_snoc (g := fun _ : Fin 1 → K => v) (y := fun a => a 0)
      (fun i => td_fn (Defs.const (v i))) (td_fn (Defs.var 0))) (formula_def ha φ)

end Restrict

/-- The restricted exponential model inherits the full definable completeness scheme. -/
theorem restricted_dc {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (ha : Agrees K) (hd : DC K) :
    let e : K → K := E
    letI : L.Structure K := restricted K e
    DC K := by
  change @DC K (restricted K E)
  intro n φ v hn hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨y, hy⟩ := definable_lub ha hd (Restrict.fiber_def ha φ v) hn
    ⟨b, fun x hx => hb x hx⟩
  exact ⟨y, fun _ => ⟨fun _ hx => hy.1 hx, fun hz => hy.2 fun x hx => hz x hx⟩⟩

#print axioms restricted_dc

end TarskiDC
