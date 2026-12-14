import AxValuePoly
import AxDerivation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Adjoining a transcendental element. For a finite list of linear factors,
it suffices to prescribe the derivative of the smallest factor and control the
coefficients and pairwise differences with this factor. -/

namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

theorem prescribe (hx : Transcendental A x) (d : Derivation C K K) (b : K) :
    ∃ e : Derivation C K K, (∀ a ∈ A, e a = d a) ∧ e x = b := by
  have ha : AlgebraicIndependent A (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨δ,hδ⟩ := TarskiAxSupport.FieldDerivation.derivation_of_independent ha
    (fun _ => b - d x)
  refine ⟨d + δ.restrictScalars C, ?_, ?_⟩
  · intro a ha
    have h : δ a = 0 := δ.map_algebraMap (⟨a,ha⟩ : A)
    rw [Derivation.add_apply, Derivation.restrictScalars_apply, h, add_zero]
  · have h : δ x = b - d x := hδ ()
    rw [Derivation.add_apply, Derivation.restrictScalars_apply, h, add_sub_cancel]

def Factors (A : IntermediateField C K) (x : K) : Set K :=
  {z | z ∈ A ∨ x-z ∈ A}

theorem Feasible.factors (h : Feasible C χ (A : Set K)) (hx : Transcendental A x) :
    Feasible C χ (Factors A x) := by
  classical
  intro T hT
  let B := T.filter (fun z => z ∉ A)
  have hb (z) (hz : z ∈ B) : x-z ∈ A :=
    (hT (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2
  rcases B.eq_empty_or_nonempty with he|he
  · apply h T
    intro z hz
    by_contra hn
    have : z ∈ B := Finset.mem_filter.mpr ⟨hz,hn⟩
    simp [he] at this
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image B v he
  have hza := hb z hz
  let S := T.filter (· ∈ A) ∪ B.image (fun y => y-z)
  have hs (y) (hy : y ∈ B) : y-z ∈ A := by
    simpa only [sub_sub_sub_cancel_left] using A.sub_mem hza (hb y hy)
  have ha : (S : Set K) ⊆ (A : Set K) := by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · exact (Finset.mem_filter.mp h).2
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact hs u hu
  obtain ⟨d,hd⟩ := h S ha
  obtain ⟨e,he,hex⟩ := prescribe hx d (χ.w z * z + d (x-z))
  have hg (y) (hy : y ∈ S) : Good χ e y := by
    intro hn
    rw [he _ (ha hy)]
    exact hd y hy hn
  have hz' : Good χ e z := by
    intro hn
    have hez : e z = χ.w z * z := by
      calc
        _ = e x - e (x-z) := by rw [map_sub, sub_sub_cancel]
        _ = _ := by rw [he _ hza,hex,add_sub_cancel_right]
    rw [hez,sub_self,map_zero]; exact vpos v hn
  refine ⟨e, fun y hy => ?_⟩
  by_cases hy' : y ∈ A
  · exact hg _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hy'⟩))
  have hym : y ∈ B := Finset.mem_filter.mpr ⟨hy,hy'⟩
  have hd' := hg (y-z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hym))
  have hval : v (y-z+z) = max (v (y-z)) (v z) := by
    apply le_antisymm (v.map_add ..)
    rw [sub_add_cancel]
    exact max_le (v.map_sub_le le_rfl (hmin y hym)) (hmin y hym)
  simpa using hd'.add hz' hval

theorem SaturatedEuler.new_value (h : SaturatedEuler χ A)
    (hx : x ≠ 0) (hn : ∀ m : ℕ, 0 < m → ∀ a : A, v x ^ m ≠ v (a : K)) :
    x ∈ A := by
  have ht : Transcendental A x := by
    apply transcendental_iff.mpr
    intro p hp
    by_contra hne
    exact (new_value_poly (χ := χ) (S := Factors A x) hx hne (fun m hm _ => hn m hm)).1 hp
  apply h.by_poly (h.base.factors ht)
  intro p
  rcases eq_or_ne p 0 with rfl|hp
  · rw [map_zero]; exact Request.pure (fun _ => Good.zero)
  exact (new_value_poly hx hp (fun m hm _ => hn m hm)).2
    (fun _ ha => Or.inl ha) (Gets.mem (Or.inr (by rw [sub_self]; exact A.zero_mem)))

theorem SaturatedEuler.of_closed (h : SaturatedEuler χ A)
    [IsAlgClosed A] (hx : Transcendental A x) : x ∈ A := by
  apply h.by_poly (h.base.factors hx)
  have hprod (s : Multiset A) :
      Gets C χ (Factors A x) (aeval x (s.map (fun a => X - Polynomial.C a)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
      exact Request.pure (fun _ => Good.one)
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      exact Gets.mul (Gets.mem (Or.inr (by rw [sub_sub_cancel]; exact a.property))) ih
  intro p
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C]
  exact Gets.mul (Gets.mem (Or.inl p.leadingCoeff.property)) (hprod p.roots)

end TarskiAx
