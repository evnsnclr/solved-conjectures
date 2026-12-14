import LiftJacobian

/-!
# A regular system imposing rational linear relations

To lift any regular solution, we may change its defining system before lifting.
Keep the rational linear constraints on the exponential arguments as rows, and
complete to a regular system by selecting some of the old rows. This replaces
the elimination of dependent exponential arguments in Berarducci–Gallinaro,
arXiv:2603.08365v3, Lemma 14.1 for the present application.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l : ℕ}

/-- A row of the exponential Jacobian. -/
def row (g : Fin l → Fin n) (a : Coordinates n l → ℝ)
    (q : MvPolynomial (Coordinates n l) ℚ) : Fin n → ℝ :=
  fun j ↦ aeval a (pderiv (.inl j) q) +
    ∑ i, if g i = j then aeval a (pderiv (.inr i) q) * a (.inr i) else 0

theorem complete_rows (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    {ι : Type} [Finite ι] (R : ι → MvPolynomial (Coordinates n l) ℚ)
    (hR : ∀ i, aeval a (R i) = 0) (hL : LinearIndependent ℝ (row g a ∘ R)) :
    ∃ Q : Equations n l, (∀ k, aeval a (Q k) = 0) ∧ (expJac g Q a).det ≠ 0 ∧
      Set.range R ⊆ Set.range Q := by
  classical
  have hsi : LinearIndepOn ℝ (row g a) (Set.range R) :=
    (linearIndepOn_range_iff hL.injective.of_comp (row g a)).mpr hL
  let t := Set.range R ∪ Set.range P
  have hst : Set.range R ⊆ t := Set.subset_union_left
  let s := hsi.extend hst
  have hs : s ⊆ t := hsi.extend_subset hst
  have hsli : LinearIndependent ℝ (row g a ∘ (Subtype.val : s → _)) :=
    hsi.linearIndepOn_extend hst
  have hsp : Submodule.span ℝ (Set.range (row g a ∘ (Subtype.val : s → _))) = ⊤ := by
    have hP : LinearIndependent ℝ (row g a ∘ P) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hreg
    rw [Set.range_comp, Subtype.range_coe, hsi.span_image_extend_eq_span_image hst]
    apply top_unique
    rw [← hP.span_eq_top_of_card_eq_finrank' (by simp)]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨P i, Or.inr (Set.mem_range_self i), rfl⟩
  have hsfin : s.Finite := ((Set.finite_range R).union (Set.finite_range P)).subset hs
  let := hsfin.fintype
  have hcard : Fintype.card s = n := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hsli hsp.ge)]
    simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let Q : Equations n l := fun i ↦ (e i).val
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    rcases hs (e i).property with ⟨j,hj⟩|⟨j,hj⟩
    · exact (congrArg (aeval a) hj.symm).trans (hR j)
    · exact (congrArg (aeval a) hj.symm).trans (ha j)
  · have h : LinearIndependent ℝ (expJac g Q a).row := hsli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
  · intro q hq
    obtain ⟨i,hi⟩ := e.surjective ⟨q,hsi.subset_extend hst hq⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem constrain_arguments (g : Fin l → Fin n) (hg : Function.Injective g)
    (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    {κ : Type} [Fintype κ] (b : κ → Fin l)
    (hspan : ∀ i, a (.inl (g i)) ∈ Submodule.span ℚ
      (Set.range fun j ↦ a (.inl (g (b j))))) :
    ∃ Q : Equations n l, (∀ k, aeval a (Q k) = 0) ∧ (expJac g Q a).det ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] (z : Coordinates n l → K),
        (∀ k, aeval z (Q k) = 0) →
        ∀ i, z (.inl (g i)) ∈ Submodule.span ℚ (Set.range fun j ↦ z (.inl (g (b j)))) := by
  classical
  let I := {i : Fin l // i ∉ Set.range b}
  choose c hc using fun i : I ↦ (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  let R : I → MvPolynomial (Coordinates n l) ℚ := fun i ↦
    X (.inl (g i)) - ∑ j, C (c i j) * X (.inl (g (b j)))
  have ev {K : Type} [Field K] [CharZero K] (z : Coordinates n l → K) (i : I) :
      aeval z (R i) = 0 ↔ (∑ j, c i j • z (.inl (g (b j)))) = z (.inl (g i)) := by
    unfold R
    rw [map_sub, sub_eq_zero, eq_comm]
    simp [map_sum, Rat.smul_def]
  have hR : ∀ i, aeval a (R i) = 0 := fun i ↦ (ev a i).mpr (hc i)
  have hrow (i k : I) : row g a (R i) (g k) = if i = k then 1 else 0 := by
    have hne (j : κ) : b j ≠ k := fun hj ↦ k.property ⟨j,hj⟩
    simp [row, R, map_sum, Pi.single_apply, hg.eq_iff, hne,
      Subtype.val_inj]
  have hli : LinearIndependent ℝ (row g a ∘ R) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have h := congrFun hd (g i)
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hrow, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hji
      simp [hji]
    · simp
  obtain ⟨Q,hQ,hr,hs⟩ := complete_rows g P a ha hreg R hR hli
  refine ⟨Q,hQ,hr,?_⟩
  intro K _ _ z hz i
  by_cases hi : i ∈ Set.range b
  · obtain ⟨j,rfl⟩ := hi
    exact Submodule.subset_span (Set.mem_range_self j)
  · let k : I := ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hs (Set.mem_range_self k)
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c k, (ev z k).mp ?_⟩
    rw [← hj, hz]

end TarskiLift
