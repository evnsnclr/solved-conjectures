import RankCoeffs

/-!
Among unbounded integer combinations of a fixed finite family there is
one of slowest growth in the ordinary Archimedean order. We allow the
possibility that the unbounded coordinate is an auxiliary variable, with
every exponential input bounded. The finite-class argument compares
all integer combinations to account for cancellations.
-/
noncomputable section
namespace TarskiDC.Rank
open ArchimedeanClass
variable {M N ι : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] [Fintype ι]

theorem hull_zero (M N : Type) [Field M] [Field N] [LinearOrder N]
    [IsOrderedRing N] [Algebra M N] : Hull M (0 : N) :=
  ⟨0, by simp⟩

theorem abs_mem_field (K : IntermediateField M N) {u : N} (h : u ∈ K) : |u| ∈ K := by
  rcases le_total 0 u with hu|hu
  · rwa [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu]
    exact neg_mem h

theorem hull_abs {u : N} : Hull M |u| ↔ Hull M u := by simp [Hull]

theorem hull_neg {u : N} : Hull M (-u) ↔ Hull M u := by simp [Hull]

def unboundedClasses (M : Type) [Field M] [Algebra M N] (x : ι → N) :
    Set (ArchimedeanClass N) :=
  {r | ∃ c : ι → ℤ, mk (lin x c) = r ∧ ¬ Hull M (lin x c)}

theorem finite_classes (M : Type) [Field M] [Algebra M N] (x : ι → N) :
    (unboundedClasses M x).Finite := by
  classical
  let S := unboundedClasses M x
  choose w hw hu using fun r : S => r.property
  have h : LinearIndependent ℤ w := by
    apply linearIndependent_iff'.mpr
    intro s c hc r hr
    by_contra hne
    let t := s.filter fun i => c i ≠ 0
    have ht : t.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr,hne⟩⟩
    let a (i : S) := c i • lin x (w i)
    have ha (i) (hi : i ∈ t) : mk (a i) = (i : ArchimedeanClass N) := by
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [show a i = (c i : N) * lin x (w i) by simp only [a, zsmul_eq_mul],
        mk_mul, mk_intCast hci, zero_add, hw]
    have hm : StrictMonoOn (mk ∘ a) (t : Set S) := by
      intro i hi j hj hij
      rw [Function.comp_apply, Function.comp_apply, ha i hi, ha j hj]
      exact hij
    have hz : ∑ i ∈ t, a i = 0 := by
      rw [Finset.sum_subset (Finset.filter_subset _ s) ?_]
      · have he := congrArg (lin x) hc
        rw [map_sum, map_zero] at he
        simp only [map_zsmul] at he
        exact he
      · intro i hi hn
        have hci : c i = 0 := by
          by_contra hci
          exact hn (Finset.mem_filter.mpr ⟨hi, hci⟩)
        simp [a, hci]
    have hh := mk_sum ht hm
    rw [hz, mk_zero, ha _ (Finset.min'_mem _ _)] at hh
    apply hu (t.min' ht)
    rw [← hw (t.min' ht), top_eq_mk_iff] at hh
    rw [hh]
    exact hull_zero M N
  exact Set.finite_coe_iff.mp h.finite

theorem slow_element (K : IntermediateField M N) {z : N} (hz : z ∈ K)
    (hz' : ¬ Hull M z) {x : ι → N} (hx : ∀ i, x i ∈ K) :
    ∃ u : N, u ∈ K ∧ 1 < u ∧ ¬ Hull M u ∧
      ∀ c : ι → ℤ, ¬ Hull M (lin x c) → ∃ k : ℕ, u ≤ (k : N) * |lin x c| := by
  classical
  have hlarge (a : N) (h : ¬ Hull M a) : 1 < |a| :=
    lt_of_not_ge fun h' => h ⟨1, by simpa using h'⟩
  let S := unboundedClasses M x
  by_cases hs : S.Nonempty
  · let := (finite_classes M x).fintype
    let : Nonempty S := hs.to_subtype
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
      (fun r : S => r.val) Finset.univ_nonempty
    obtain ⟨v, hv, hu⟩ := r.property
    refine ⟨|lin x v|, abs_mem_field K (lin_mem K hx v), hlarge _ hu,
      mt hull_abs.mp hu, ?_⟩
    intro c h
    have hle : mk (lin x c) ≤ mk (lin x v) := by
      rw [hv]
      exact hr ⟨_, c, rfl, h⟩ (Finset.mem_univ _)
    obtain ⟨k, hk⟩ := mk_le_mk.mp hle
    exact ⟨k, by simpa only [nsmul_eq_mul] using hk⟩
  · exact ⟨|z|, abs_mem_field K hz, hlarge _ hz', mt hull_abs.mp hz',
      fun c h => (hs ⟨_, c, rfl, h⟩).elim⟩

end TarskiDC.Rank
#print axioms TarskiDC.Rank.finite_classes
#print axioms TarskiDC.Rank.slow_element
