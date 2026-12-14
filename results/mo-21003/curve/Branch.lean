import Wedge

/-!
# The two branch fibres of a fourth-power base change

Write f − a = (b − f)t⁴. Differentiating this relation removes the pole
of tʲ df/(f−a) for j ≥ 1 wherever t and f are local functions. If t
has a pole, interchange a and b and use 1/t with exponent 4 − j.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle

noncomputable section
namespace MO21003

variable {k : Type} {F : Type*} [Field k] [Field F]

/-- Re-express the cover and the weighted form in the inverse parameter. -/
theorem inverse_branch {f a b t : F} (hr : f-a = (b-f)*t^4) (hfa : f ≠ a)
    {j : ℕ} (hj : j ≤ 4) :
    f ≠ b ∧ f-b = (a-f)*(t⁻¹)^4 ∧ t^j/(f-a) = -((t⁻¹)^(4-j)/(f-b)) := by
  have hne := hr ▸ sub_ne_zero.mpr hfa
  have ht4 := (mul_ne_zero_iff.mp hne).2
  have ht : t ≠ 0 := by rintro rfl; simp at ht4
  have hfb := (mul_ne_zero_iff.mp hne).1
  refine ⟨(sub_ne_zero.mp hfb).symm, ?_, ?_⟩
  · rw [← neg_sub f a, hr, inv_pow, neg_mul, mul_inv_cancel_right₀ ht4, neg_sub]
  · rw [← neg_sub b f, div_neg, neg_neg, hr, inv_pow_sub₀ ht hj, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring

private theorem deriv_branch [Algebra k F] (δ : Derivation k F F) {a b f t : F}
    (ha : δ a = 0) (hb : δ b = 0) (hab : a ≠ b)
    (hr : f-a = (b-f)*t^4) (hfa : f ≠ a) :
    t * δ f / (f-a) = 4 * (b-f) * δ t / (b-a) := by
  have he := congrArg δ hr
  rw [map_sub, ha, sub_zero, δ.leibniz, map_sub, hb, zero_sub, smul_eq_mul, smul_eq_mul,
    δ.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_neg, ← sub_eq_add_neg] at he
  have he' : δ f + t^4 * δ f = (b-f) * (4 * (t^3 * δ t)) := by
    simpa using eq_sub_iff_add_eq.mp he
  rw [div_eq_div_iff (sub_ne_zero.mpr hfa) (sub_ne_zero.mpr hab.symm)]
  calc
    t * δ f * (b-a) = t * (b-f) * (δ f + t^4 * δ f) := by
      rw [show b-a = (b-f) + (f-a) by ring, hr]
      ring
    _ = _ := by rw [he',hr]; ring

variable {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ Sp k}
  (h : SmoothN π 2) {p : Y} {a b : k} {f t : Y.Fn}

/-- The pole cancels in the differential identity without choosing a uniformizer. -/
theorem branch_identity (hab : a ≠ b) (hr : f - π.spFn a = (π.spFn b - f) * t^4)
    (hfa : f ≠ π.spFn a) (v : Y.Fn) {j : ℕ} (hj : 0 < j) :
    t^j / (f - π.spFn a) * h.genericVolume ![f,v] =
      (t^(j-1) * 4 * (π.spFn b - f) * (π.spFn b - π.spFn a)⁻¹) * h.genericVolume ![t,v] := by
  let := π.spFn.toAlgebra
  obtain ⟨δ,hδ⟩ := volume_derivation h v
  have he := deriv_branch (a := π.spFn a) (b := π.spFn b) δ
    (δ.map_algebraMap a) (δ.map_algebraMap b)
    (π.spFn.injective.ne hab) hr hfa
  rw [← hδ, ← hδ]
  calc
    _ = t^(j-1) * (t * δ f / (f - π.spFn a)) := by
      rw [← mul_div_assoc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
      ring
    _ = _ := by rw [he]; ring

/-- A local expression as a multiple of df ∧ dv suffices at either branch
after choosing a parameter with no pole. -/
theorem regular_branch (hab : a ≠ b) (hr : f - π.spFn a = (π.spFn b - f) * t^4)
    (hfa : f ≠ π.spFn a) (hf : f ∈ Y.fnLocal p) (ht : t ∈ Y.fnLocal p)
    {C v : Y.Fn} (hC : C ∈ Y.fnLocal p) (hv : v ∈ Y.fnLocal p)
    {j : ℕ} (hj : 0 < j) :
    (canonical π).Regular p
      (t^j / (f - π.spFn a) * (C * h.genericVolume ![f,v])) := by
  rw [mul_left_comm, branch_identity h hab hr hfa v hj, ← mul_assoc]
  apply regular_volume_pair h _ ht hv
  have hu : (π.spFn b - π.spFn a)⁻¹ ∈ Y.fnLocal p := by
    rw [← map_sub, ← map_inv₀]
    exact π.spFn_mem p _
  have h4 : (4 : Y.Fn) ∈ Y.fnLocal p := ⟨4, by rw [map_ofNat]⟩
  exact mul_mem hC (mul_mem (mul_mem (mul_mem (pow_mem ht _) h4)
    (sub_mem (π.spFn_mem p _) hf)) hu)

end MO21003

#print axioms MO21003.inverse_branch
#print axioms MO21003.regular_branch
