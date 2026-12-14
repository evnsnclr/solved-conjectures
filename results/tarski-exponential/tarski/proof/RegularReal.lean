import LiftJacobian

/-!
# Isolation of regular real exponential roots

The strict derivative calculation below follows the algebraic derivation
calculation adapted from OpenAI in LiftSupport.lean. The inverse function
theorem gives local injectivity and openness at every regular point.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial Filter
open scoped Topology
variable {n l : ℕ}

def graph {K : Type} (e : K → K) (g : Fin l → Fin n) (x : Fin n → K) :
    Coordinates n l → K := Sum.elim x (e ∘ x ∘ g)

def system {K : Type} [Field K] [CharZero K] (e : K → K) (g : Fin l → Fin n)
    (P : Equations n l) (x : Fin n → K) : Fin n → K :=
  fun k ↦ aeval (graph e g x) (P k)

theorem hasStrictFDerivAt_aeval {ι : Type} [Fintype ι]
    (x : Fin n → ℝ) (z : (Fin n → ℝ) → ι → ℝ)
    (d : ι → (Fin n → ℝ) →L[ℝ] ℝ)
    (hd : ∀ i, HasStrictFDerivAt (fun y ↦ z y i) (d i) x) (p : MvPolynomial ι ℚ) :
    HasStrictFDerivAt (fun y ↦ aeval (z y) p) (∑ i, aeval (z x) (pderiv i p) • d i) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    exact hasStrictFDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, add_smul, Finset.sum_add_distrib]
    convert! hp.mul (hd k) using 1
    rw [Finset.smul_sum, add_comm]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [pderiv_X, Ne.symm hik]
      · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul, smul_comm]

theorem regular_deriv (g : Fin l → Fin n) (P : Equations n l) (x : Fin n → ℝ)
    (hreg : (expJac g P (graph Real.exp g x)).det ≠ 0) :
    ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      HasStrictFDerivAt (system Real.exp g P) (e : _ →L[ℝ] _) x := by
  let z := graph Real.exp g
  let d : Coordinates n l → (Fin n → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun j ↦ ContinuousLinearMap.proj j)
      (fun i ↦ Real.exp (x (g i)) • ContinuousLinearMap.proj (g i))
  have hd : ∀ i, HasStrictFDerivAt (fun y ↦ z y i) (d i) x := by
    rintro (j|i)
    · exact hasStrictFDerivAt_apply j x
    · exact (hasStrictFDerivAt_apply (g i) x).exp
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ∑ i, aeval (z x) (pderiv i (P k)) • d i
  have hD : HasStrictFDerivAt (system Real.exp g P) L x := by
    apply hasStrictFDerivAt_pi''
    intro k
    exact hasStrictFDerivAt_aeval x z d hd (P k)
  have hinj : Function.Injective L := by
    refine injective_iff_map_eq_zero L |>.mpr ?_
    intro v hv
    have h : ∀ i, d i v = 0 := by
      apply kernel_expJac g P (z x) hreg (fun i ↦ d i v)
      · intro i
        rfl
      · intro k
        have hk := congrFun hv k
        simpa only [L, ContinuousLinearMap.pi_apply, sum_apply,
          smul_apply, Pi.zero_apply] using hk
    exact funext (fun j ↦ h (.inl j))
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,hD⟩

theorem regular_isolated (g : Fin l → Fin n) (P : Equations n l) (x : Fin n → ℝ)
    (hreg : (expJac g P (graph Real.exp g x)).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, (∀ i, |y i - x i| ≤ r) →
      system Real.exp g P y = system Real.exp g P x → y = x := by
  obtain ⟨e,he⟩ := regular_deriv g P x hreg
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he.eventually_left_inverse
  refine ⟨r,hr,fun y hy h ↦ ?_⟩
  have hd : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    simpa [Real.norm_eq_abs] using hy
  have hh := hr' hd
  change he.localInverse _ _ _ (system Real.exp g P y) = y at hh
  rw [h, he.localInverse_apply_image] at hh
  exact hh.symm

end TarskiLift
