import CoverEquation
import StalkJacobian
import Affine
import PoleTest

/-!
# A sufficient condition on two adjoint polynomials at infinity

Only valued fields containing the rational plane enter the remaining
condition. Every affine point is handled by the branch identity and
a certificate of smoothness. Both charts of the parameter line enter.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.LineBundle
open scoped TensorProduct
namespace MO21003
noncomputable section

def AtInfinity (f p : Binary) (a : ℚ) : Prop :=
  ∀ (K Γ : Type) [Field K] [Algebra ℚ K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (ρ : Binary →+* K), Function.Injective ρ →
    (∀ n : ℕ, n ≠ 0 → V (n : K) = 1) →
    ¬ (V (ρ (MvPolynomial.X 0)) ≤ 1 ∧ V (ρ (MvPolynomial.X 1)) ≤ 1) →
    PoleTest V (ρ (MvPolynomial.X 0)) (ρ (MvPolynomial.X 1))
      (ρ p / ρ (f - MvPolynomial.C a))

variable {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ sp ℚ} {f p : Binary} {a b : ℚ}

theorem AtInfinity.regular (ht : AtInfinity f p a)
    (h : Geometry.SmoothN π 2) (P : Y) [IsDiscreteValuationRing (Y.Os P)]
    {ρ : Binary →+* Y.Fn} (hρ : Function.Injective ρ)
    (hn : ¬ (ρ (MvPolynomial.X 0) ∈ Y.fnLocal P ∧ ρ (MvPolynomial.X 1) ∈ Y.fnLocal P)) :
    (Geometry.canonical π).Regular P ((ρ p / ρ (f - MvPolynomial.C a)) *
      h.genericVolume ![ρ (MvPolynomial.X 0),ρ (MvPolynomial.X 1)]) := by
  let := π.spFn.toAlgebra
  have hV (z : Y.Fn) : (stalkValuation P).valuation z ≤ 1 ↔ z ∈ Y.fnLocal P :=
    (stalkValuation P).valuation_le_one_iff z
  obtain ⟨hnat,u,hu,J,hJ,hswap,hself,hloc⟩ := stalk_data h P
  have ht' := ht _ _ (stalkValuation P).valuation ρ hρ hnat (by rwa [hV,hV])
  have hv := ht'.bound hnat hu J hswap hself hloc
  rw [hJ, mul_assoc, mul_comm (h.genericVolume _)] at hv
  exact (hV _).mp hv

theorem weighted_regular (h : Geometry.SmoothN π 2)
    (P : Y) [IsDiscreteValuationRing (Y.Os P)]
    {ρ : Binary →+* Y.Fn} (hρ : Function.Injective ρ)
    (he : ρ = planeEval π (ρ (MvPolynomial.X 0)) (ρ (MvPolynomial.X 1)))
    (hc : ∀ c, ρ (MvPolynomial.C c) = π.spFn c)
    {t : Y.Fn} (hab : a ≠ b) (ha : AffineGood f a) (hb : AffineGood f b)
    (ha' : AtInfinity f p a) (hb' : AtInfinity f p b)
    (hr : ρ f - π.spFn a = (π.spFn b - ρ f) * t^4)
    (hf : ρ f ≠ π.spFn a) {j : ℕ} (hj : 0 < j) (hj' : j < 4) :
    (Geometry.canonical π).Regular P (t^j / (ρ f - π.spFn a) *
      (ρ p * h.genericVolume ![ρ (MvPolynomial.X 0),ρ (MvPolynomial.X 1)])) := by
  by_cases hn : ρ (MvPolynomial.X 0) ∈ Y.fnLocal P ∧ ρ (MvPolynomial.X 1) ∈ Y.fnLocal P
  · have hw := regular_affine_branch h hab ha hb (t := t)
      (by rw [← he]; exact hr) (by rw [← he]; exact hf) hn.1 hn.2 p hj hj'
    rw [← he] at hw
    exact hw
  have aux (c : ℚ) (hv : AtInfinity f p c) (u : Y.Fn) (hu : u ∈ Y.fnLocal P) (m : ℕ) :
      (Geometry.canonical π).Regular P (u^m / (ρ f - π.spFn c) *
        (ρ p * h.genericVolume ![ρ (MvPolynomial.X 0),ρ (MvPolynomial.X 1)])) := by
    have hz := hv.regular h P hρ hn
    rw [map_sub,hc,Regular] at hz
    rw [Regular]
    convert mul_mem (pow_mem hu m) hz using 1
    ring
  rcases (stalkValuation P).mem_or_inv_mem t with ht | ht
  · exact aux a ha' t ht j
  obtain ⟨_,_,hi⟩ := inverse_branch hr hf hj'.le
  rw [hi,Regular,neg_mul,mul_neg]
  exact neg_mem (aux b hb' t⁻¹ ht _)

end
end MO21003
#print axioms MO21003.weighted_regular
