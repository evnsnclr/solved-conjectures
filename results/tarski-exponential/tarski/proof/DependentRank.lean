import LiftJacobian

/-!
# Rank bound with dependent exponential arguments

The defect forms of a regular solution span its differentials. Any independent
subfamily of these forms gives a rationally independent family of exponential
arguments, by logarithmic differentiation of integer relations. This permits
using the rational rank instead of the number of exponential coordinates in the
transcendence-degree estimate.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l : ℕ} {E : Type} [Field E] [CharZero E]

/-- The graph respects integer relations among the arguments. -/
def ExpRelations (g : Fin l → Fin n) (z : Coordinates n l → E) : Prop :=
  (∀ i, z (.inr i) ≠ 0) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → Fin l) (c : ι → ℤ),
    (∑ i, c i • z (.inl (g (b i)))) = 0 → (∏ i, z (.inr (b i)) ^ c i) = 1

omit [CharZero E] in
theorem expRelations_of_addChar (e : AddChar E E)
    (g : Fin l → Fin n) (z : Coordinates n l → E)
    (he : ∀ i, z (.inr i) = e (z (.inl (g i)))) : ExpRelations g z := by
  classical
  refine ⟨fun i ↦ (he i).symm ▸ (e.val_isUnit _).ne_zero, ?_⟩
  intro ι _ b c h
  have hprod (s : Finset ι) : (∏ i ∈ s, z (.inr (b i)) ^ c i) =
      e (∑ i ∈ s, c i • z (.inl (g (b i)))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e.map_add_eq_mul,
        e.map_zsmul_eq_zpow, he]
  rw [hprod, h, e.map_zero_eq_one]

section Dlog
variable {ι : Type} {V : Type} [AddCommGroup V] [Module E V] [Module ℚ V]
  (D : Derivation ℚ E V)

theorem dlog_prod (s : Finset ι) (y : ι → E) (hy : ∀ i, y i ≠ 0) :
    (∏ i ∈ s, y i)⁻¹ • D (∏ i ∈ s, y i) = ∑ i ∈ s, (y i)⁻¹ • D (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu : (∏ i ∈ s, y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hy i)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih, D.leibniz, smul_add,
      smul_smul, smul_smul, show (y a * ∏ i ∈ s, y i)⁻¹ * y a = (∏ i ∈ s, y i)⁻¹ by
        field_simp [hy a],
      show (y a * ∏ i ∈ s, y i)⁻¹ * (∏ i ∈ s, y i) = (y a)⁻¹ by
        field_simp [hy a], add_comm]

theorem dlog_zpow (y : E) (hy : y ≠ 0) (c : ℤ) :
    (y ^ c)⁻¹ • D (y ^ c) = c • (y⁻¹ • D y) := by
  rw [D.leibniz_zpow, smul_comm, smul_smul, zpow_sub₀ hy, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hy), one_mul]

theorem integer_relation_of_independent_defects [Fintype ι] (x y : ι → E)
    (hy : ∀ i, y i ≠ 0) (hv : LinearIndependent E (fun i ↦ D (y i) - y i • D (x i)))
    (c : ι → ℤ) (hx : ∑ i, c i • x i = 0) (hprod : ∏ i, y i ^ c i = 1) :
    ∀ i, c i = 0 := by
  have hs := dlog_prod D Finset.univ (fun i ↦ y i ^ c i) (fun i ↦ zpow_ne_zero _ (hy i))
  simp only [hprod, Derivation.map_one_eq_zero, smul_zero, dlog_zpow D _ (hy _)] at hs
  have ht := congrArg D hx
  simp only [map_sum, map_zsmul, map_zero] at ht
  have hh := Fintype.linearIndependent_iff.mp hv (fun i ↦ (c i : E) * (y i)⁻¹)
  have hh' : ∀ i, (c i : E) * (y i)⁻¹ = 0 := by
    apply hh
    simp only [mul_smul, smul_sub, inv_smul_smul₀ (hy _), Int.cast_smul_eq_zsmul,
      Finset.sum_sub_distrib, ht, ← hs, sub_zero]
  intro i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hh' i)).resolve_right (inv_ne_zero (hy i)))

end Dlog

/-- A bound by the size of any rational spanning family. -/
theorem trdeg_le_of_regular_span (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → E) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) (he : ExpRelations g z)
    {κ : Type} [Fintype κ] (u : κ → E)
    (hspan : ∀ i, z (.inl (g i)) ∈ Submodule.span ℚ (Set.range u)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) ≤ Fintype.card κ := by
  classical
  let F := IntermediateField.adjoin ℚ (Set.range z)
  let w : Coordinates n l → F := fun i ↦ ⟨z i, IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i)⟩
  have hw (k : Fin n) : aeval w (P k) = 0 := by
    apply F.val.injective
    change F.val (aeval w (P k)) = F.val 0
    exact (comp_aeval_apply w F.val (P k)).trans ((hz k).trans (map_zero F.val).symm)
  have hwreg : (expJac g P w).det ≠ 0 := by
    intro h
    apply hreg
    change (expJac g P (F.val ∘ w)).det = 0
    exact (map_expJac_det F.val g P w).symm.trans
      ((congrArg F.val h).trans (map_zero F.val))
  have hwgen : IntermediateField.adjoin ℚ (Set.range w) = ⊤ := by
    apply top_unique
    rintro ⟨x, hx⟩ hmem
    clear hmem
    change x ∈ IntermediateField.adjoin ℚ (Set.range z) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r => exact IntermediateField.algebraMap_mem _ r
    | add x y _ _ ihx ihy => exact add_mem ihx ihy
    | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    | inv x _ ih => exact inv_mem ih
  let : Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range z))
  let D := KaehlerDifferential.D ℚ F
  let v (i : Fin l) := D (w (.inr i)) - w (.inr i) • D (w (.inl (g i)))
  obtain ⟨ι,b,hb,hsp,hli⟩ := exists_linearIndependent' F v
  let : Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let x (i : ι) := w (.inl (g (b i)))
  let y (i : ι) := w (.inr (b i))
  have hi : LinearIndependent ℚ (fun i ↦ z (.inl (g (b i)))) := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
    intro c hc
    have hy (i) : y i ≠ 0 := by
      intro h
      exact he.1 (b i) ((congrArg F.val h).trans (map_zero F.val))
    apply integer_relation_of_independent_defects D x y hy hli c
    · apply F.val.injective
      rw [map_sum, map_zero]
      simp only [map_zsmul]
      exact hc
    · apply F.val.injective
      rw [map_prod, map_one]
      simp only [map_zpow₀]
      exact he.2 ι b c hc
  have hc := linearIndependent_le_span' _ hi (Set.range u)
    (by rintro _ ⟨i,rfl⟩; exact hspan (b i))
  rw [← Cardinal.mk_fintype] at hc
  rw [← Support.DifferentialDimension.kaehler_rank_eq_trdeg ℚ F, ← rank_top F Ω[F⁄ℚ],
    ← span_defects g P w hw hwreg hwgen, ← hsp]
  exact (rank_span_le _).trans (Cardinal.mk_range_le.trans
    (hc.trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype κ))))

end TarskiLift
