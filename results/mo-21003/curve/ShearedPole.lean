import SplitPole

/-!
# Applying the valuation alternatives after a rational shear

The shear replaces x by x + cy, and the denominator is normalized to
a monic polynomial. Its leading scalar is absorbed in the numerator.
-/

open Polynomial
namespace MO21003
noncomputable section

variable {K Γ : Type} [Field K] [Algebra ℚ K] [LinearOrderedCommGroupWithZero Γ]
    (ρ : Binary →+* K)

private theorem plane_constant (a : ℚ) :
    ρ (MvPolynomial.C a) = algebraMap ℚ K a :=
  RingHom.congr_fun (Subsingleton.elim (ρ.comp MvPolynomial.C) (algebraMap ℚ K)) a

private theorem sheared_coordinate_ne_zero (hi : Function.Injective ρ) (c : ℚ) :
    ρ (MvPolynomial.X 0) + algebraMap ℚ K c * ρ (MvPolynomial.X 1) ≠ 0 := by
  rw [← plane_constant ρ, ← map_mul, ← map_add]
  intro h
  have he := hi (h.trans (map_zero ρ).symm)
  have hv := congrArg (MvPolynomial.eval ![(1 : ℚ), 0]) he
  simp at hv

omit [Algebra ℚ K] in
private theorem denominator_ne_zero {f P : Binary} (hi : Function.Injective ρ)
    (hd : P.totalDegree + 3 ≤ f.totalDegree) (a : ℚ) :
    ρ (f - MvPolynomial.C a) ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp (hi (hz.trans (map_zero ρ).symm))
  rw [he, MvPolynomial.totalDegree_C] at hd
  omega

private theorem eval_member_shear (c : ℚ) (f : Binary) :
    (member (shear c f)
      (ρ (MvPolynomial.X 0) + algebraMap ℚ K c * ρ (MvPolynomial.X 1))).eval
       (ρ (MvPolynomial.X 1)) = ρ f := by
  rw [member, eval_map]
  exact shear_eval_hom ρ c f

private theorem normalized_denominator {f : Binary} {c μ : ℚ} {p : ℚ[X][X]}
    (hμ : μ ≠ 0) (he : shear c f = C (C μ) * p) (a : ℚ) :
    let x := ρ (MvPolynomial.X 0) + algebraMap ℚ K c * ρ (MvPolynomial.X 1)
    ρ (f - MvPolynomial.C a) = algebraMap ℚ K μ *
      (member (p - C (C (a/μ))) x).eval (ρ (MvPolynomial.X 1)) := by
  dsimp only
  have h := eval_member_shear ρ c f
  rw [he, member_constant_mul, eval_mul, eval_C] at h
  rw [map_sub, plane_constant, ← h, member_sub_constant, eval_sub, eval_C,
    mul_sub, map_div₀, mul_div_cancel₀ _ ((_root_.map_ne_zero (algebraMap ℚ K)).mpr hμ)]

private theorem outside_after_shear (V : Valuation K Γ)
    (hnat : ∀ n : ℕ, n ≠ 0 → V (n : K) = 1) {s y : K}
    (hn : ¬ (V s ≤ 1 ∧ V y ≤ 1)) (c : ℚ) :
    ¬ (V (s + algebraMap ℚ K c * y) ≤ 1 ∧ V y ≤ 1) := by
  rintro ⟨hx, hy⟩
  apply hn
  refine ⟨?_, hy⟩
  have hcy : V (algebraMap ℚ K c * y) ≤ 1 := by
    rw [V.map_mul]
    exact (mul_le_of_le_one_left zero_le (rational_le_one V hnat c)).trans hy
  simpa using V.map_sub_le hx hcy

/-- Given the strict inequalities at the chosen branch parameter, the pole
test holds for every embedding outside the affine chart. -/
theorem sheared_pole_test {f P : Binary} {c μ a : ℚ} (hμ : μ ≠ 0) {p : ℚ[X][X]}
    (hm : p.Monic) (hd : p.natDegree = f.totalDegree)
    (he : shear c f = C (C μ) * p) (hP : P.totalDegree + 3 ≤ f.totalDegree)
    (h : ∀ (L Λ : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L]
      [LinearOrderedCommGroupWithZero Λ] (v : Valuation L Λ) (z u : L),
      1 < v z → GenericResidue v ℚ u →
      StrictAdjoint v z (member (shear c P) z) (member p z - C (algebraMap ℚ L (a / μ))))
    (V : Valuation K Γ) (hi : Function.Injective ρ)
    (hnat : ∀ n : ℕ, n ≠ 0 → V (n : K) = 1)
    (hn : ¬ (V (ρ (MvPolynomial.X 0)) ≤ 1 ∧ V (ρ (MvPolynomial.X 1)) ≤ 1)) :
    PoleTest V (ρ (MvPolynomial.X 0)) (ρ (MvPolynomial.X 1))
      (ρ P / ρ (f - MvPolynomial.C a)) := by
  let x := ρ (MvPolynomial.X 0) + algebraMap ℚ K c * ρ (MvPolynomial.X 1)
  let y := ρ (MvPolynomial.X 1)
  let p' := p - C (C (a / μ))
  let q' := C (C μ⁻¹) * shear c P
  have hm' : p'.Monic := monic_sub_constant hm (by omega) _
  have hd' : q'.natDegree + 1 < p'.natDegree := by
    have hq : q'.natDegree ≤ P.totalDegree :=
      (natDegree_C_mul_le _ _).trans (natDegree_shear_le c P)
    unfold p'
    rw [natDegree_sub_C]
    omega
  have hf : ρ (f - MvPolynomial.C a) = algebraMap ℚ K μ * (member p' x).eval y :=
    normalized_denominator ρ hμ he a
  have hden : (member p' x).eval y ≠ 0 :=
    right_ne_zero_of_mul (hf ▸ denominator_ne_zero ρ hi hP a)
  have hq : (member q' x).eval y = (algebraMap ℚ K μ)⁻¹ * ρ P := by
    unfold q' x y
    rw [member_constant_mul, eval_mul, eval_C, eval_member_shear, map_inv₀]
  have hw : ρ P / ρ (f - MvPolynomial.C a) =
      (member q' x).eval y / (member p' x).eval y := by
    rw [hf, hq, div_mul_eq_div_div, div_eq_mul_inv (ρ P), mul_comm (ρ P)]
  refine ⟨c, sheared_coordinate_ne_zero ρ hi c, ?_⟩
  rw [hw]
  apply pole_alternatives hm' hd' hnat (outside_after_shear V hnat hn c) hden
  intro L Λ _ _ _ _ v z u hz hu
  unfold p' q'
  rw [member_sub_constant, member_constant_mul]
  intro w hw'
  rw [eval_mul, eval_C, mul_left_comm z, v.map_mul, hu.trivial v _ (inv_ne_zero hμ), one_mul]
  exact h L Λ v z u hz hu w hw'

end
end MO21003
#print axioms MO21003.sheared_pole_test
