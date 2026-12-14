import ScalarTest
import Wedge

/-! # The fourth-power equation in the marked function field -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped TensorProduct Polynomial
namespace MO21003
noncomputable section

theorem cover_relation (a b : ℚ) :
    cover a b 4 - RatFunc.C a = (RatFunc.C b - cover a b 4) * RatFunc.X ^ 4 := by
  have hn : (1 + Polynomial.X ^ 4 : ℚ[X]) ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) he
    simp at h0
  have hz := (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hn
  have he := div_mul_cancel₀ (algebraMap ℚ[X] (RatFunc ℚ)
    (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 4)) hz
  change cover a b 4 * _ = _ at he
  rw [map_add, map_one, map_pow, map_add, map_mul, map_pow] at he
  change cover a b 4 * (1 + RatFunc.X ^ 4) = RatFunc.C a + RatFunc.C b * RatFunc.X ^ 4 at he
  linear_combination he

variable {f : Binary} [Algebra (base f) (RatFunc ℚ)] {Y : Scheme.{0}} [IsIntegral Y]
local notation "T" => K2 ⊗[base f] RatFunc ℚ

theorem polynomialValue_eq (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) :
    polynomialValue e = planeEval π (planeCoordinates e 0) (planeCoordinates e 1) := by
  let := π.spFn.toAlgebra
  apply MvPolynomial.ringHom_ext
  · intro c
    exact DFunLike.congr_fun (Subsingleton.elim ((polynomialValue e).comp MvPolynomial.C)
      ((planeEval π (planeCoordinates e 0) (planeCoordinates e 1)).comp MvPolynomial.C)) c
  · intro i
    change _ = MvPolynomial.aeval ![planeCoordinates e 0,planeCoordinates e 1] (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]
    fin_cases i <;> rfl

theorem polynomialValue_C (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) (c : ℚ) :
    polynomialValue e (MvPolynomial.C c) = π.spFn c :=
  DFunLike.congr_fun (Subsingleton.elim ((polynomialValue e).comp MvPolynomial.C) π.spFn) c

theorem on_cover_equation (π : Y ⟶ sp ℚ) (e : Y.Fn ≃+* T) {a b : ℚ}
    (hp : algebraMap (base f) (RatFunc ℚ) (baseParameter f) = cover a b 4) :
    polynomialValue e f - π.spFn a = (π.spFn b - polynomialValue e f) * parameterValue e ^ 4 := by
  let φ : K2 →ₐ[base f] T := Algebra.TensorProduct.includeLeft
  let ψ : RatFunc ℚ →ₐ[base f] T := Algebra.TensorProduct.includeRight
  let θ := e.symm.toRingHom.comp ψ.toRingHom
  have he : polynomialValue e f = θ (cover a b 4) := by
    rw [← hp]
    exact congrArg e.symm ((φ.commutes (baseParameter f)).trans
      (ψ.commutes (baseParameter f)).symm)
  have hc (c : ℚ) : θ (RatFunc.C c) = π.spFn c :=
    DFunLike.congr_fun (Subsingleton.elim (θ.comp RatFunc.C) π.spFn) c
  have h := congrArg θ (cover_relation a b)
  rw [map_sub,map_mul,map_sub,map_pow,hc,hc,← he] at h
  exact h

end
end MO21003
#print axioms MO21003.on_cover_equation
