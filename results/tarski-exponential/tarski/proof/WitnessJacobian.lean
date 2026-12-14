import WitnessFlow

/-!
# Cofactor directions

Choose an equation k. A polynomial vector field on the exponential graph is
given by column k of the adjugate Jacobian. Directional differentiation of p
along it is the determinant with row k replaced by the gradient of p.
-/

noncomputable section
namespace TarskiLift.Witness
open MvPolynomial
variable {n : ℕ}

abbrev jac (P : Equations n n) (x : Fin n → ℝ) :=
  expJac id P (graph Real.exp id x)

def detPoly (P : Equations n n) : Poly n :=
  (expJac id P (X : Coordinates n n → Poly n)).det

theorem ev_detPoly (P : Equations n n) (x : Fin n → ℝ) :
    ev (detPoly P) x = (jac P x).det := by
  unfold ev detPoly
  rw [map_expJac_det]
  simp [Function.comp_def, jac]

def grad (p : Poly n) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ev (pderiv (.inl j) p) x + ev (pderiv (.inr j) p) x * Real.exp (x j)

theorem jac_row (P : Equations n n) (x : Fin n → ℝ) (k : Fin n) :
    jac P x k = grad (P k) x := by
  funext j
  simp [jac, expJac, grad, ev, graph]

theorem jac_replace (P : Equations n n) (x : Fin n → ℝ) (k : Fin n) (p : Poly n) :
    jac (Function.update P k p) x = (jac P x).updateRow k (grad p x) := by
  ext i j
  by_cases hi : i = k
  · subst i
    rw [jac_row, Function.update_self, Matrix.updateRow_self]
  · rw [jac_row, Function.update_of_ne hi, Matrix.updateRow_ne hi, jac_row]

theorem grad_coord (x : Fin n → ℝ) (i : Fin n) :
    grad (X (.inl i)) x = Pi.single i 1 := by
  funext j
  simp [grad,ev,Pi.single_apply,eq_comm]

def D (P : Equations n n) (k : Fin n) (p : Poly n) : Poly n :=
  detPoly (Function.update P k p)

def field (P : Equations n n) (k : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ev (D P k (X (.inl i))) x

theorem field_cofactor (P : Equations n n) (k : Fin n) (x : Fin n → ℝ) (i : Fin n) :
    field P k x i = (jac P x).adjugate i k := by
  unfold field D
  rw [ev_detPoly,jac_replace,grad_coord,Matrix.adjugate_apply]

theorem ev_D (P : Equations n n) (k : Fin n) (p : Poly n) (x : Fin n → ℝ) :
    ev (D P k p) x = ∑ j, grad p x j * field P k x j := by
  unfold D
  rw [ev_detPoly, jac_replace, ← Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, field_cofactor]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem deriv_along_field (P : Equations n n) (k : Fin n) (p : Poly n) (γ : ℝ → Fin n → ℝ)
    (t : ℝ) (hγ : HasDerivAt γ (field P k (γ t)) t) :
    HasDerivAt (fun s ↦ ev p (γ s)) (ev (D P k p) (γ t)) t := by
  let z := graph Real.exp (id : Fin n → Fin n)
  let d : Coordinates n n → (Fin n → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun j ↦ ContinuousLinearMap.proj j)
      (fun i ↦ Real.exp (γ t i) • ContinuousLinearMap.proj i)
  have hd : ∀ i, HasStrictFDerivAt (fun y ↦ z y i) (d i) (γ t) := by
    rintro (j|i)
    · exact hasStrictFDerivAt_apply j (γ t)
    · exact (hasStrictFDerivAt_apply i (γ t)).exp
  have h := (hasStrictFDerivAt_aeval (γ t) z d hd p).hasFDerivAt.comp_hasDerivAt t hγ
  apply h.congr_deriv
  rw [ev_D, Fintype.sum_sum_type]
  simp [sum_apply, smul_apply, d, z, grad, ev, add_mul, Finset.sum_add_distrib, mul_assoc]

end TarskiLift.Witness
