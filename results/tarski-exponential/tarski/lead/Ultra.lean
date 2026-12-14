import Fields
import Root
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Topology.Order.IsLUB

/-! A single ultrapower suffices to ensure every real occurs as a standard
part. This avoids a saturation assumption in the subsequent semantic step. -/
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter ArchimedeanClass
open scoped Topology
noncomputable section
namespace TarskiDC

def FullResidue (M : Type*) [Field M] [LinearOrder M] [IsOrderedRing M] : Prop :=
  ∀ r : ℝ, ∃ x : M, 0 ≤ mk x ∧ stdPart x = r

abbrev U := Filter.hyperfilter ℕ
abbrev Up (M : Type*) := U.toFilter.Product fun _ : ℕ => M
def rep {M : Type*} (f : ℕ → M) : Up M := (f : Up M)

variable {M : Type*} [L.Structure M]

theorem up_sent (M : Type*) [L.Structure M] (φ : L.Sentence) :
    Up M ⊨ φ ↔ M ⊨ φ := by
  have : Nonempty M := ⟨zeroR M⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const

theorem up_le (f g : ℕ → M) :
    leR (rep f) (rep g) ↔ ∀ᶠ i in U.toFilter, leR (f i) (g i) := by
  have h := relMap_quotient_mk' (L := L) (U.toFilter.productSetoid (fun _ : ℕ => M))
    rLe (![f,g] : Fin 2 → ℕ → M)
  have hl : (fun j => rep ((![f,g] : Fin 2 → ℕ → M) j)) = ![rep f,rep g] := by
    funext j; fin_cases j <;> rfl
  have hr (i : ℕ) : (fun j => (![f,g] : Fin 2 → ℕ → M) j i) = ![f i,g i] := by
    funext j; fin_cases j <;> rfl
  unfold leR
  rw [← hl]
  refine h.trans ?_
  exact eventually_congr (Eventually.of_forall fun i => by rw [hr])

def constMap (x : M) : Up M := rep (fun _ => x)

theorem map_f {n : ℕ} (s : L.Functions n) (v : Fin n → M) :
    Structure.funMap (L := L) s (fun i => constMap (v i)) =
    constMap (Structure.funMap (L := L) s v) :=
  Ultraproduct.funMap_cast (M := fun _ : ℕ => M) (u := U) s (fun i _ => v i)

section
variable [Field M] [LinearOrder M] [Field (Up M)] [LinearOrder (Up M)]

def diagonal (a : Agrees M) (b : Agrees (Up M)) : M →+* Up M where
  toFun := constMap
  map_zero' := by
    rw [← a.zero, ← b.zero]
    unfold zeroR
    rw [← map_f]
    exact congrArg _ (Subsingleton.elim _ _)
  map_one' := by
    rw [← a.one, ← b.one]
    unfold oneR
    rw [← map_f]
    exact congrArg _ (Subsingleton.elim _ _)
  map_add' x y := by
    rw [← a.add, ← b.add]
    unfold plus
    rw [← map_f]
    congr 1
    funext i; fin_cases i <;> rfl
  map_mul' x y := by
    rw [← a.mul, ← b.mul]
    unfold times
    rw [← map_f]
    congr 1
    funext i; fin_cases i <;> rfl

variable [IsOrderedRing M] [IsOrderedRing (Up M)]

theorem up_full (a : Agrees M) (b : Agrees (Up M)) : FullResidue (Up M) := by
  intro r
  obtain ⟨q,_,_,hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto
    Rat.cast_mono r
  let f := fun i => (q i : M)
  let x := rep f
  have diag (t : ℚ) : rep (fun _ => (t : M)) = (t : Up M) := map_ratCast (diagonal a b) t
  have hl (s : ℚ) (hs : (s : ℝ) < r) : (s : Up M) ≤ x := by
    rw [← diag, ← b.le]
    apply (up_le _ _).mpr
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hq.eventually (lt_mem_nhds hs)] with i hi
    exact (a.le _ _).mpr (Rat.cast_le.mpr (Rat.cast_lt (K := ℝ) |>.mp hi).le)
  have hu (t : ℚ) (ht : r < (t : ℝ)) : x ≤ (t : Up M) := by
    rw [← diag, ← b.le]
    apply (up_le _ _).mpr
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hq.eventually (show ∀ᶠ z : ℝ in 𝓝 r, z < (t : ℝ) from Iio_mem_nhds ht)] with i hi
    exact (a.le _ _).mpr (Rat.cast_le.mpr (Rat.cast_lt (K := ℝ) |>.mp hi).le)
  obtain ⟨l,hlo⟩ := exists_rat_lt r
  obtain ⟨u,hup⟩ := exists_rat_gt r
  have hx : 0 ≤ mk x := (le_min (mk_ratCast_nonneg l) (mk_ratCast_nonneg u)).trans
    (min_le_mk_of_le_of_le (hl l hlo) (hu u hup))
  refine ⟨x,hx,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
    exact hs'.not_ge (by simpa only [stdPart_ratCast] using stdPart_monotoneOn hx (mk_ratCast_nonneg s) (hu s hs))
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
    exact hs.not_ge (by simpa only [stdPart_ratCast] using stdPart_monotoneOn (mk_ratCast_nonneg s) hx (hl s hs'))

end
end TarskiDC

namespace TarskiDC

/-- Every model in this class has full real residue, together with
commutation of standard part and unrestricted exp on the finite subring. -/
def ResidueCase : Prop :=
  ∀ (M : Type) [L.Structure M] [Field M] [LinearOrder M] [IsOrderedRing M],
    Agrees M → ExpLaws (E : M → M) → DC M → FullResidue M →
    (∀ x : M, 0 ≤ mk x → 0 ≤ mk (E x) ∧ stdPart (E x) = Real.exp (stdPart x)) →
    M ≅[L] ℝ

theorem to_real (h : ResidueCase) (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    M ≅[L] ℝ := by
  have hu : Up M ⊨ dcTheory := Theory.model_iff _ |>.mpr fun φ hφ =>
    (up_sent M φ).mpr ((Theory.model_iff _).mp hm φ hφ)
  obtain ⟨f,o,i,a,_⟩ := field_exists (Theory.model_union_iff.mp hm).1
  obtain ⟨g,p,j,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have t := h (Up M) b hE ((dc_model_iff _).mp hu).2 (up_full a b)
    (fun _ hx => ⟨hE.finite hx,hE.standard hx⟩)
  exact elementarilyEquivalent_iff.mpr fun φ =>
    (up_sent M φ).symm.trans (t.realize_sentence φ)

theorem complete_of_residue (h : ResidueCase) : dcTheory.IsComplete := by
  have : ℝ ⊨ dcTheory := dc_model_real
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N =>
      (to_real h M M.is_model).trans (to_real h N N.is_model).symm⟩

theorem of_full_residue (sc : TarskiExponentialFunctionProblem.RealSchanuelConjecture)
    (h : TarskiExponentialFunctionProblem.RealSchanuelConjecture → ResidueCase) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_semantic sc (fun s => complete_of_residue (h s))

#print axioms TarskiDC.of_full_residue
end TarskiDC
