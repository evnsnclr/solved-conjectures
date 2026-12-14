import RegularReal

/-!
The exponential graph over a coefficient field. This is the counterpart
of WitnessJacobian for an arbitrary ring map M →+* N. A polynomial D P k p
computes the directional derivative of p along the kth cofactor column.
At a point where every replacement by a vanishing polynomial is singular,
the vanishing ideal induces a finite linear differential system.
-/
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial

abbrev Poly (M : Type) [Field M] (n : ℕ) := MvPolynomial (Coordinates n n) M
variable {M N : Type} [Field M] [Field N] {n : ℕ}

/-- A scalar derivative in an arbitrary ordered field. -/
def Deriv [LinearOrder N] (g : N → N) (x b : N) : Prop :=
  ∀ ε : N, 0 < ε → ∃ δ : N, 0 < δ ∧
    ∀ y : N, |y-x| < δ → |g y - g x - b * (y-x)| ≤ ε * |y-x|

def gradPoly (p : Poly M n) (j : Fin n) : Poly M n :=
  pderiv (.inl j) p + pderiv (.inr j) p * X (.inr j)

def detPoly (P : Fin n → Poly M n) : Poly M n :=
  (Matrix.of fun i => gradPoly (P i)).det

def D (P : Fin n → Poly M n) (k : Fin n) (p : Poly M n) : Poly M n :=
  detPoly (Function.update P k p)

variable (f : M →+* N) (d : N → N)

def ev (p : Poly M n) (x : Fin n → N) : N := eval₂ f (graph d id x) p

def grad (p : Poly M n) (x : Fin n → N) (j : Fin n) : N :=
  ev f d (pderiv (.inl j) p) x + ev f d (pderiv (.inr j) p) x * d (x j)

def jac (P : Fin n → Poly M n) (x : Fin n → N) : Matrix (Fin n) (Fin n) N :=
  Matrix.of fun i => grad f d (P i) x

@[simp] theorem ev_coord (i : Fin n) (x : Fin n → N) :
    ev f d (X (.inl i)) x = x i := by simp [ev, graph]

@[simp] theorem ev_exp (i : Fin n) (x : Fin n → N) :
    ev f d (X (.inr i)) x = d (x i) := by simp [ev, graph]

theorem ev_detPoly (P : Fin n → Poly M n) (x : Fin n → N) :
    ev f d (detPoly P) x = (jac f d P x).det := by
  change eval₂Hom f (graph d id x) _ = _
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [jac, gradPoly, grad, ev, graph]

theorem jac_replace (P : Fin n → Poly M n) (x : Fin n → N) (k : Fin n) (p : Poly M n) :
    jac f d (Function.update P k p) x = (jac f d P x).updateRow k (grad f d p x) := by
  ext i j
  by_cases hi : i = k
  · subst i
    simp [jac]
  · simp [jac, Function.update_of_ne hi, Matrix.updateRow_ne hi]

theorem grad_coord (x : Fin n → N) (i : Fin n) :
    grad f d (X (.inl i)) x = Pi.single i 1 := by
  funext j
  by_cases h : i = j <;> simp [grad, ev, Pi.single_apply, eq_comm, h]

theorem jac_coord (x : Fin n → N) :
    jac f d (fun i => X (.inl i)) x = 1 := by
  ext i j
  simp [jac, grad_coord, Pi.single_apply, Matrix.one_apply, eq_comm]

theorem ev_D (P : Fin n → Poly M n) (k : Fin n) (p : Poly M n) (x : Fin n → N) :
    ev f d (D P k p) x = ∑ j, grad f d p x j * (jac f d P x).adjugate j k := by
  unfold D
  rw [ev_detPoly, jac_replace, ← Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem ev_D_div (P : Fin n → Poly M n) (k : Fin n) (p : Poly M n) (x : Fin n → N) :
    ev f d (D P k p) x / (jac f d P x).det =
      ∑ j, grad f d p x j * ((jac f d P x).adjugate j k / (jac f d P x).det) := by
  simp only [ev_D, Finset.sum_div, mul_div_assoc]

/-- Finite generation of the ideal, including an explicit system of
coefficients for all differentiated generators. -/
theorem tangent_ideal (P : Fin n → Poly M n) (k : Fin n) (a : Fin n → N)
    (htan : ∀ p, ev f d p a = 0 → ev f d (D P k p) a = 0) :
    ∃ (m : ℕ) (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n),
      (∀ i, ev f d (q i) a = 0) ∧
      (∀ i x, ev f d (D P k (q i)) x = ∑ j, ev f d (c i j) x * ev f d (q j) x) ∧
      ∀ x, (∀ i, ev f d (q i) x = 0) → ∀ p, ev f d p a = 0 → ev f d p x = 0 := by
  let I : Ideal (Poly M n) := RingHom.ker (eval₂Hom f (graph d id a))
  have hI (p : Poly M n) : p ∈ I ↔ ev f d p a = 0 := Iff.rfl
  obtain ⟨m, q, hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have qzero (i) : ev f d (q i) a = 0 := by
    rw [← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have repr (p : Poly M n) (hp : ev f d p a = 0) : ∃ c : Fin m → Poly M n,
      ∀ x, ev f d p x = ∑ j, ev f d (c j) x * ev f d (q j) x := by
    rw [← hI, ← hq] at hp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
    refine ⟨c, fun x => ?_⟩
    rw [← hc]
    simp only [ev, smul_eq_mul, eval₂_sum, eval₂_mul]
  choose c hc using fun i => repr (D P k (q i)) (htan _ (qzero i))
  refine ⟨m, q, c, qzero, hc, ?_⟩
  intro x hx p hp
  obtain ⟨r, hr⟩ := repr p hp
  rw [hr]
  simp [hx]

end TarskiDC.Reg
#print axioms TarskiDC.Reg.ev_D_div
#print axioms TarskiDC.Reg.tangent_ideal
