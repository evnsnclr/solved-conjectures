import RankBound

/-!
Finite integer combinations of exponential input slots. Rank-nullity over
the integers gives a family of bounded inputs and another family independent
modulo the convex hull, with no denominator choices or additional exponentials.
-/

noncomputable section
namespace TarskiDC.Rank
open Module
variable {M N ι : Type} [Field M] [Field N] [Algebra M N] [Fintype ι]

abbrev lin (x : ι → N) := Fintype.linearCombination ℤ x

theorem lin_mem (K : IntermediateField M N) {x : ι → N} (hx : ∀ i, x i ∈ K)
    (c : ι → ℤ) : lin x c ∈ K :=
  K.sum_mem fun i _ => zsmul_mem (hx i) (c i)

variable [LinearOrder N] [IsOrderedRing N] {e : N → N}

omit [IsOrderedRing N] in
theorem exp_lin (he : ExpLaws e) (x : ι → N) (c : ι → ℤ) :
    e (lin x c) = ∏ i, e (x i) ^ c i := by
  classical
  let E : AddChar N N := ⟨e, he.zero, he.add⟩
  have aux (s : Finset ι) : E (∑ i ∈ s, c i • x i) = ∏ i ∈ s, E (x i) ^ c i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, E.map_add_eq_mul, ih, E.map_zsmul_eq_zpow]
  exact aux Finset.univ

omit [IsOrderedRing N] in
theorem exp_lin_mem (he : ExpLaws e) (K : IntermediateField M N)
    {x : ι → N} (hx : ∀ i, e (x i) ∈ K)
    (c : ι → ℤ) : e (lin x c) ∈ K := by
  rw [exp_lin he]
  exact K.prod_mem fun i _ => zpow_mem (hx i) (c i)

def hullModule (M N : Type) [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] : Submodule ℤ N :=
  AddSubgroup.toIntSubmodule {
    carrier := {x : N | Hull M x}
    zero_mem' := ⟨0, by simp⟩
    neg_mem' := by
      rintro x ⟨a, ha⟩
      exact ⟨a, by simpa using ha⟩
    add_mem' := by
      rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a+b, by rw [map_add]; exact (abs_add_le x y).trans (add_le_add ha hb)⟩
  }

/-- Independent families in the submodule of bounded combinations and
its quotient. Their sizes add up to the size of the original family. -/
theorem split_inputs (M : Type) [Field M] [Algebra M N] (x : ι → N) :
    ∃ (d m : ℕ) (v : Fin d → ι → ℤ) (u : Fin m → ι → ℤ),
      d + m = Fintype.card ι ∧
      (∀ c : Fin d → ℤ, Hull M (lin (fun j => lin x (v j)) c) → ∀ j, c j = 0) ∧
      (∀ i, Hull M (lin x (u i))) ∧ LinearIndependent ℤ u := by
  let S : Submodule ℤ (ι → ℤ) := (hullModule M N).comap (lin x)
  let d := finrank ℤ ((ι → ℤ) ⧸ S)
  let m := finrank ℤ S
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank
    (show d ≤ finrank ℤ ((ι → ℤ) ⧸ S) from le_rfl)
  choose v hv using fun i => S.mkQ_surjective (w i)
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank
    (show m ≤ finrank ℤ S from le_rfl)
  refine ⟨d, m, v, fun i => (u i).val, ?_, ?_, fun i => (u i).property, ?_⟩
  · exact S.finrank_quotient_add_finrank.trans (Module.finrank_pi ℤ)
  · intro c hc
    have hs : (∑ i, c i • v i) ∈ S := by
      change lin x (∑ i, c i • v i) ∈ hullModule M N
      rw [map_sum]
      simp only [map_zsmul]
      exact hc
    have hq : S.mkQ (∑ i, c i • v i) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr hs
    simp only [map_sum, map_zsmul, hv] at hq
    exact Fintype.linearIndependent_iff.mp hw c hq
  · exact hu.map' S.subtype (LinearMap.ker_eq_bot.mpr S.injective_subtype)

omit [LinearOrder N] [IsOrderedRing N] in
/-- Removing standard parts of bounded forms preserves integral
independence, provided the original family was independent modulo M. -/
theorem independent_shifts (x : ι → N)
    (hind : ∀ (c : ι → ℤ) (r : M), lin x c = algebraMap M N r → ∀ i, c i = 0)
    {κ : Type} [Fintype κ] (u : κ → ι → ℤ) (hu : LinearIndependent ℤ u)
    (r : κ → M) :
    ∀ c : κ → ℤ, (∑ j, c j • (lin x (u j) - algebraMap M N (r j))) = 0 →
      ∀ j, c j = 0 := by
  intro c hc
  apply Fintype.linearIndependent_iff.mp hu
  apply funext
  apply hind _ (∑ j, c j • r j)
  simp only [map_sum, map_zsmul]
  simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hc
  exact hc

end TarskiDC.Rank

#print axioms TarskiDC.Rank.split_inputs
#print axioms TarskiDC.Rank.independent_shifts
