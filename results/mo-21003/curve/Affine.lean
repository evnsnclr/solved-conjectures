import Branch
import Critical

/-!
# Regularity on the fourth-power cover wherever x and y are finite

Use a Bézout identity on the affine fibre. One summand cancels the
denominator. The two partial derivatives in the remaining summands turn
dx ∧ dy into df ∧ dy and −df ∧ dx. The fourth-power calculation now
applies even if the valuation is centred at a closed point of the plane.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle
open MvPolynomial

namespace MO21003

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ Sp k}
  (h : SmoothN π 2) {p : Y} {a b : k} {x y t : Y.Fn}
  {f : MvPolynomial (Fin 2) k}

private theorem affine_decomposition (ha : AffineGood f a)
    (hfa : planeEval π x y f ≠ π.spFn a) (A m : Y.Fn) :
    ∃ U V W : MvPolynomial (Fin 2) k,
    m / (planeEval π x y f - π.spFn a) * (A * h.genericVolume ![x,y]) =
      (m * A * planeEval π x y U) * h.genericVolume ![x,y] +
      m / (planeEval π x y f - π.spFn a) *
        ((A * planeEval π x y V) * h.genericVolume ![planeEval π x y f,y]) +
      m / (planeEval π x y f - π.spFn a) *
        ((-A * planeEval π x y W) * h.genericVolume ![planeEval π x y f,x]) := by
  obtain ⟨U,V,W,he⟩ := ha
  have he' := congrArg (planeEval π x y) he
  have hc : planeEval π x y (C a) = π.spFn a := by
    let := π.spFn.toAlgebra
    exact aeval_C ![x,y] a
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hc, map_one] at he'
  refine ⟨U,V,W,?_⟩
  rw [volume_planeEval h x y y, volume_planeEval h x y x, volume_self, volume_self,
    volume_swap h y x]
  let s := m / (planeEval π x y f - π.spFn a)
  have hcancel : s * (planeEval π x y f - π.spFn a) = m := div_mul_cancel₀ _ (sub_ne_zero.mpr hfa)
  calc
    _ = (s * (A * h.genericVolume ![x,y])) *
        (planeEval π x y U * (planeEval π x y f - π.spFn a) +
         planeEval π x y V * planeEval π x y (pderiv 0 f) +
         planeEval π x y W * planeEval π x y (pderiv 1 f)) := by rw [he',mul_one]
    _ = _ := by
      simp only [show m / (planeEval π x y f - π.spFn a) = s from rfl]
      rw [← hcancel]
      ring

theorem regular_affine_local (hab : a ≠ b) (ha : AffineGood f a)
    (hr : planeEval π x y f - π.spFn a = (π.spFn b - planeEval π x y f) * t^4)
    (hfa : planeEval π x y f ≠ π.spFn a)
    (hx : x ∈ Y.fnLocal p) (hy : y ∈ Y.fnLocal p) (ht : t ∈ Y.fnLocal p)
    {A : Y.Fn} (hA : A ∈ Y.fnLocal p) {j : ℕ} (hj : 0 < j) :
    (canonical π).Regular p
      (t^j / (planeEval π x y f - π.spFn a) * (A * h.genericVolume ![x,y])) := by
  obtain ⟨U,V,W,he⟩ := affine_decomposition h ha hfa A (t^j)
  have hm := planeEval_mem (π := π) hx hy
  have hU := regular_volume_pair h (mul_mem (mul_mem (pow_mem ht j) hA) (hm U)) hx hy
  have hV := regular_branch h hab hr hfa (hm f) ht (mul_mem hA (hm V)) hy hj
  have hW := regular_branch h hab hr hfa (hm f) ht (mul_mem (neg_mem hA) (hm W)) hx hj
  rw [he, Regular, mul_add, mul_add]
  exact add_mem (add_mem hU hV) hW

local instance (p : Y) : IsDomain (Y.Os p) :=
  inferInstanceAs (IsDomain (Y.presheaf.stalk p))

/-- All DVRs where both affine coordinates are finite, for either parameter
chart and every polynomial numerator. -/
theorem regular_affine_branch [IsDiscreteValuationRing (Y.Os p)]
    (hab : a ≠ b) (ha : AffineGood f a) (hb : AffineGood f b)
    (hr : planeEval π x y f - π.spFn a = (π.spFn b - planeEval π x y f) * t^4)
    (hfa : planeEval π x y f ≠ π.spFn a)
    (hx : x ∈ Y.fnLocal p) (hy : y ∈ Y.fnLocal p)
    (A : MvPolynomial (Fin 2) k) {j : ℕ} (hj : 0 < j) (hj' : j < 4) :
    (canonical π).Regular p
      (t^j / (planeEval π x y f - π.spFn a) *
        (planeEval π x y A * h.genericVolume ![x,y])) := by
  have hA := planeEval_mem (π := π) hx hy A
  rcases (stalkValuation p).mem_or_inv_mem t with ht | ht
  · exact regular_affine_local h hab ha hr hfa hx hy ht hA hj
  obtain ⟨hfb,hr',he⟩ := inverse_branch hr hfa hj'.le
  have hreg := regular_affine_local h hab.symm hb hr' hfb hx hy ht hA (Nat.sub_pos_of_lt hj')
  rw [he, Regular, neg_mul, mul_neg]
  exact neg_mem hreg

end MO21003

#print axioms MO21003.regular_affine_branch
