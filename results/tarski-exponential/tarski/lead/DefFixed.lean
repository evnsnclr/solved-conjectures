import DefTerms
import Contraction
import Cuts

/-! Definable fixed points in the actual FC language. The two cuts use
arbitrary tuples and field parameters, but no symbol naming those parameters
is added to the recursive theory. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiContract TarskiLift
namespace TarskiDC
namespace Defs

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n l : ℕ} {α : Type} (a : Agrees K) {T : (Fin n → K) → Fin n → K}

def CoordinatesDef (T : (Fin n → K) → Fin n → K) : Prop :=
  ∀ (α : Type) (u : Fin n → α) (i : Fin n), Td fun v : α → K => T (v ∘ u) i

include a in
theorem approxDef (ht : CoordinatesDef T) (c : Fin n → K) (r : K)
    (t : α) (u : Fin n → α) : D fun v : α → K => v ∘ u ∈ approx T c r (v t) := by
  apply conj
  · apply allIdx
    intro i
    exact absle a (sub a (var (u i)) (const (c i))) (const r)
  · apply allIdx
    intro i
    exact absle a (sub a (ht α u i) (var (u i))) (var t)

include a in
theorem lowerDef (ht : CoordinatesDef T) (c : Fin n → K) (r : K) :
    (Set.univ : Set K).Definable₁ L (lowerBounds (errors T c r)) := by
  let p (v t : Fin 1 → K) := t 0 ∈ errors T c r → v 0 ≤ t 0
  have h : D fun v : Fin 1 → K => ∀ t, p v t := by
    apply allVec p
    apply impl
    · apply conj
      · exact le a (const 0) (var (Sum.inr 0 : Fin 1 ⊕ Fin 1))
      exact someVec (fun (v : Fin 1 ⊕ Fin 1 → K) x => x ∈ approx T c r (v (.inr 0)))
        (approxDef (α := (Fin 1 ⊕ Fin 1) ⊕ Fin n) a ht c r (.inl (.inr 0)) Sum.inr)
    · exact le a (var (Sum.inl 0 : Fin 1 ⊕ Fin 1)) (var (Sum.inr 0 : Fin 1 ⊕ Fin 1))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext v
  exact ⟨fun hb t ht' => hb ht', fun hh b hb => hh (fun _ => b) hb⟩

include a in
theorem cutDef (ht : CoordinatesDef T) (c : Fin n → K) (r : K) (i : Fin n) :
    (Set.univ : Set K).Definable₁ L (cut T c r i) := by
  let p (v t : Fin 1 → K) := 0 < t 0 ∧ ∀ x ∈ approx T c r (t 0), v 0 ≤ x i
  have h : D fun v : Fin 1 → K => ∃ t, p v t := by
    apply someVec p
    apply conj
    · simpa only [D, Set.compl_ofPred, not_le, Function.comp_apply] using
        (le a (var (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) (const 0)).compl
    · apply allVec (fun (v : (Fin 1 ⊕ Fin 1) → K) x => x ∈ approx T c r (v (.inr 0)) →
        v (.inl 0) ≤ x i)
      exact impl (approxDef (α := (Fin 1 ⊕ Fin 1) ⊕ Fin n) a ht c r (.inl (.inr 0)) Sum.inr)
        (le a (var (Sum.inl (Sum.inl 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n)) (var (Sum.inr i : (Fin 1 ⊕ Fin 1) ⊕ Fin n)))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext v
  exact ⟨fun ⟨t,ht'⟩ => ⟨fun _ => t, ht'⟩, fun ⟨t,ht'⟩ => ⟨t 0,ht'⟩⟩

theorem definable_fixed (a : Agrees K) (dc : DC K) (ht : CoordinatesDef T)
    {c : Fin n → K} {r : K} (hr : 0 ≤ r)
    (hmap : ∀ x ∈ cube c r, T x ∈ cube c r)
    (hcon : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ∀ d : K, 0 ≤ d →
      (∀ i, |x i - y i| ≤ d) → ∀ i, |T x i - T y i| ≤ d / 2) :
    ∃ x ∈ cube c r, T x = x := by
  apply fixed_point hr hmap hcon
  · intro hne hb
    obtain ⟨b,hb'⟩ := definable_lub a dc (lowerDef a ht c r) hb hne.bddAbove_lowerBounds
    exact ⟨b,isLUB_lowerBounds.mp hb'⟩
  · intro i
    exact definable_lub a dc (cutDef a ht c r i)

#print axioms definable_fixed
end Defs
end TarskiDC
