import GeneralMask
import RankBound

/-!
The upper transcendence bound for a regular system over an arbitrary
coefficient field with a mask on the exponential variables. Adapted from
LiftJacobian and DependentRank, using the differential dimension theorem
and derivation calculation credited in LiftSupport. Compare
Berarducci–Gallinaro v3, Lemmas 7.8 and 11.6.

Independent defect forms select exponential inputs which are linearly
independent modulo the coefficient field. This requires only integer
relations on the graph, including those taking values in the base field.
-/

noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg TarskiLift MvPolynomial
variable {M N : Type} [Field M] [Field N] {n : ℕ}

def masked (s : Fin n → Bool) (e : N → N) (x : Fin n → N) : Coordinates n n → N :=
  Sum.elim x (fun i => if s i then e (x i) else 0)

variable [Algebra M N]

theorem masked_eval (s : Fin n → Bool) (e : N → N) (x : Fin n → N) (p : Poly M n) :
    aeval (masked s e x) p = ev (algebraMap M N) e (prune s p) x := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp]
    cases i with
    | inl i => simp [masked, graph]
    | inr i => cases h : s i <;> simp [masked, graph, h]

/-- At a regular point every differential of a coordinate belongs to
the span of the exponential defects. Zeros in the inactive slots give
zero defects. -/
theorem span_defects (P : Fin n → Poly M n) (z : Coordinates n n → N)
    (hz : ∀ i, aeval z (P i) = 0) (hreg : aeval z (detPoly P) ≠ 0)
    (hgen : IntermediateField.adjoin M (Set.range z) = ⊤) :
    let D := KaehlerDifferential.D M N
    Submodule.span N (Set.range fun i : Fin n =>
      D (z (.inr i)) - z (.inr i) • D (z (.inl i))) = ⊤ := by
  intro D
  let S := Submodule.span N (Set.range fun i : Fin n =>
    D (z (.inr i)) - z (.inr i) • D (z (.inl i)))
  let J : Matrix (Fin n) (Fin n) N := Matrix.of fun i j => aeval z (gradPoly (P i) j)
  have hJ : J.det ≠ 0 := by
    unfold detPoly at hreg
    rw [AlgHom.map_det] at hreg
    exact hreg
  have he (i : Fin n) : S.mkQ (D (z (.inr i))) = z (.inr i) • S.mkQ (D (z (.inl i))) := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hx : ∀ j : Fin n, S.mkQ (D (z (.inl j))) = 0 := by
    apply Support.matrix_module_kernel_zero J hJ (fun j => S.mkQ (D (z (.inl j))))
    intro k
    have hk : (∑ j, aeval z (pderiv j (P k)) • S.mkQ (D (z j))) = 0 := by
      rw [show (∑ j, aeval z (pderiv j (P k)) • S.mkQ (D (z j))) =
          S.mkQ (∑ j, aeval z (pderiv j (P k)) • D (z j)) by simp only [map_sum, map_smul],
        ← Support.derivation_mv_aeval, hz, map_zero, map_zero]
    rw [Fintype.sum_sum_type] at hk
    simp only [J, Matrix.of_apply, gradPoly, map_add, map_mul, aeval_X, add_smul,
      Finset.sum_add_distrib, mul_smul, ← he]
    exact hk
  have hd : ∀ j, S.mkQ (D (z j)) = 0 := by
    rintro (j|j)
    · exact hx j
    · rw [he, hx, smul_zero]
  have hD : ∀ x : N, D x ∈ S := by
    intro x
    have hx' : x ∈ IntermediateField.adjoin M (Set.range z) := by simp [hgen]
    induction hx' using IntermediateField.adjoin_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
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

section Logarithmic
variable {ι V : Type} [AddCommGroup V] [Module N V] [Module M V]
    (D : Derivation M N V)

private theorem dlog_prod (s : Finset ι) (y : ι → N) (hy : ∀ i, y i ≠ 0) :
    (∏ i ∈ s, y i)⁻¹ • D (∏ i ∈ s, y i) = ∑ i ∈ s, (y i)⁻¹ • D (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu : (∏ i ∈ s, y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih, D.leibniz, smul_add,
      smul_smul, smul_smul, show (y a * ∏ i ∈ s, y i)⁻¹ * y a = (∏ i ∈ s, y i)⁻¹ by
        field_simp [hy a],
      show (y a * ∏ i ∈ s, y i)⁻¹ * (∏ i ∈ s, y i) = (y a)⁻¹ by
        field_simp [hy a], add_comm]

private theorem dlog_zpow (y : N) (hy : y ≠ 0) (c : ℤ) :
    (y ^ c)⁻¹ • D (y ^ c) = c • (y⁻¹ • D y) := by
  rw [D.leibniz_zpow, smul_comm, smul_smul, zpow_sub₀ hy, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hy), one_mul]

theorem independent_mod_base [Fintype ι] [CharZero N] (x y : ι → N)
    (hy : ∀ i, y i ≠ 0) (hv : LinearIndependent N (fun i => D (y i) - y i • D (x i)))
    (c : ι → ℤ) (a b : M) (hx : ∑ i, c i • x i = algebraMap M N a)
    (hprod : ∏ i, y i ^ c i = algebraMap M N b) : ∀ i, c i = 0 := by
  have hs := dlog_prod D Finset.univ (fun i => y i ^ c i) (fun i => zpow_ne_zero _ (hy i))
  simp only [hprod, D.map_algebraMap, smul_zero, dlog_zpow D _ (hy _)] at hs
  have ht := congrArg D hx
  simp only [map_sum, map_zsmul, D.map_algebraMap] at ht
  have hh := Fintype.linearIndependent_iff.mp hv (fun i => (c i : N) * (y i)⁻¹)
  have hh' : ∀ i, (c i : N) * (y i)⁻¹ = 0 := by
    apply hh
    simp only [mul_smul, smul_sub, inv_smul_smul₀ (hy _), Int.cast_smul_eq_zsmul,
      Finset.sum_sub_distrib, ht, ← hs, sub_zero]
  intro i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hh' i)).resolve_right (inv_ne_zero (hy i)))

end Logarithmic

end TarskiDC.Rank

#print axioms TarskiDC.Rank.span_defects
#print axioms TarskiDC.Rank.independent_mod_base
