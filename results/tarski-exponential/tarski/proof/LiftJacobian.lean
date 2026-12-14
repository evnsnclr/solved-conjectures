import LiftSupport

/-!
# A differential bound for exponential polynomial systems

This is the transcendence-degree part of Berarducci–Gallinaro (2603.08365v3)
Lemma 7.8. Only the algebraic equations and the indicated Jacobian are needed.
The two blocks of coordinates need not themselves be related by exponentiation.
The proof by passing to the quotient of differential forms adapts the square
Jacobian calculation in OpenAI's Algebra/FiniteTensor/JacobianAlgebraicity.lean,
lines 59–100, at the pin in LiftSupport.lean.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l : ℕ}

abbrev Coordinates (n l : ℕ) := Fin n ⊕ Fin l
abbrev Equations (n l : ℕ) := Fin n → MvPolynomial (Coordinates n l) ℚ

/-- The matrix for differentiating along yᵢ = exp(x_{g i}). -/
def expJac {A : Type} [CommRing A] [Algebra ℚ A] (g : Fin l → Fin n)
    (P : Equations n l) (z : Coordinates n l → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun k j ↦ aeval z (pderiv (.inl j) (P k)) +
    ∑ i, if g i = j then aeval z (pderiv (.inr i) (P k)) * z (.inr i) else 0

theorem map_expJac_det {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → A) :
    f (expJac g P z).det = (expJac g P (f ∘ z)).det := by
  rw [f.map_det]
  congr 1
  ext
  simp [expJac, map_sum, apply_ite f, comp_aeval_apply, Function.comp_def]

section Field
variable {E : Type} [Field E] [CharZero E]

/-- Any linear differential assignment respecting the exponential graph and
annihilating the equations vanishes at a regular point. -/
theorem kernel_expJac {V : Type} [AddCommGroup V] [Module E V]
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → E)
    (hreg : (expJac g P z).det ≠ 0) (v : Coordinates n l → V)
    (he : ∀ i, v (.inr i) = z (.inr i) • v (.inl (g i)))
    (hP : ∀ k, (∑ j, aeval z (pderiv j (P k)) • v j) = 0) :
    ∀ j, v j = 0 := by
  have h : ∀ j, v (.inl j) = 0 := by
    apply Support.matrix_module_kernel_zero (expJac g P z) hreg (fun j ↦ v (.inl j))
    intro k
    have hk := hP k
    rw [Fintype.sum_sum_type] at hk
    simp only [expJac, Matrix.of_apply, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [ite_smul, mul_smul, ← he, hk]
  rintro (j|i)
  · exact h j
  · rw [he, h, smul_zero]

/-- The ℓ forms dyᵢ − yᵢ dx_{g i} span the differentials at a regular zero
when the coordinates generate the field. -/
theorem span_defects (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → E)
    (hz : ∀ k, aeval z (P k) = 0) (hreg : (expJac g P z).det ≠ 0)
    (hgen : IntermediateField.adjoin ℚ (Set.range z) = ⊤) :
    let D := KaehlerDifferential.D ℚ E
    Submodule.span E (Set.range fun i : Fin l ↦
      D (z (.inr i)) - z (.inr i) • D (z (.inl (g i)))) = ⊤ := by
  intro D
  let S := Submodule.span E (Set.range fun i : Fin l ↦
    D (z (.inr i)) - z (.inr i) • D (z (.inl (g i))))
  have hd : ∀ j, S.mkQ (D (z j)) = 0 := by
    apply kernel_expJac g P z hreg (fun j ↦ S.mkQ (D (z j)))
    · intro i
      rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Set.mem_range_self i)
    · intro k
      rw [show (∑ j, aeval z (pderiv j (P k)) • S.mkQ (D (z j))) =
          S.mkQ (∑ j, aeval z (pderiv j (P k)) • D (z j)) by simp only [map_sum, map_smul],
        ← Support.derivation_mv_aeval, hz, map_zero, map_zero]
  have hD : ∀ x : E, D x ∈ S := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range z) := by simp [hgen]
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (Submodule.Quotient.mk_eq_zero S).mp (hd i)
    | algebraMap r => rw [D.map_algebraMap]; exact S.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact S.add_mem ihx ihy
    | inv x _ ih => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ih
    | mul x y _ _ ihx ihy =>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ ihy) (S.smul_mem _ ihx)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact hD x

/-- Algebraic dimension bound of Berarducci–Gallinaro Lemma 7.8. -/
theorem trdeg_le_of_regular (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → E) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) ≤ l := by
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
  rw [← Support.DifferentialDimension.kaehler_rank_eq_trdeg ℚ F, ← rank_top F Ω[F⁄ℚ],
    ← span_defects g P w hw hwreg hwgen]
  exact (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (by simp))

end Field

end TarskiLift
