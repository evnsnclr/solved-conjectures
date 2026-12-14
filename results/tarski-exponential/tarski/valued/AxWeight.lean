import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Derivation.Basic

/-! Separate integral-independent values by additive weights. The nonzero
weights have valuation one because they come from the coefficient field. -/

namespace TarskiAx
noncomputable section

variable {C K Γ τ : Type} [Field K] [Field C] [CharZero C] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] [Fintype τ] {v : Valuation K Γ}

/-- Data actually used from rank one and the coefficient field. -/
structure Scale (C : Type) [Field C] [Algebra C K] (v : Valuation K Γ) : Prop where
  unit : ∀ a : C, a ≠ 0 → v (algebraMap C K a) = 1
  residue : ∀ z : K, v z ≤ 1 → ∃ a : C, v (z - algebraMap C K a) < 1
  small : ∀ γ δ : Γ, γ < 1 → 0 < δ → ∃ n : ℕ, γ ^ n < δ

omit [CharZero C] in
theorem scale_of_surj (hsurj : Function.Surjective v)
    (hunit : ∀ a : C, a ≠ 0 → v (algebraMap C K a) = 1)
    (hres : ∀ z : K, v z ≤ 1 → ∃ a : C, v (z - algebraMap C K a) < 1)
    (harch : ∀ z w : K, 1 < v z → ∃ n : ℕ, v w < v z ^ n) : Scale C v := by
  refine ⟨hunit,hres,?_⟩
  intro γ δ hγ hδ
  by_cases h : γ = 0
  · exact ⟨1, by simpa [h]⟩
  obtain ⟨z, hz⟩ := hsurj γ⁻¹
  obtain ⟨w, hw⟩ := hsurj δ⁻¹
  obtain ⟨n,hn⟩ := harch z w (by rw [hz]; exact one_lt_inv₀ (pos_of_ne_zero h) |>.mpr hγ)
  rw [hw, hz, inv_pow] at hn
  exact ⟨n, (inv_lt_inv₀ hδ (pow_pos (pos_of_ne_zero h) _)).mp hn⟩

/-- A logarithmic weight. The value on zero is never used. -/
structure Weight (v : Valuation K Γ) where
  w : K → K
  mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → w (a*b) = w a + w b
  same : ∀ {a b}, v a = v b → w a = w b
  unit : ∀ {a}, w a ≠ 0 → v (w a) = 1

variable (H : Scale C v)
include H

private theorem extendWeight (t : τ → K) (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0)
    (b : τ → C) : ∃ χ : Weight v, ∀ j, χ.w (t j) = algebraMap C K (b j) := by
  classical
  let a (x : K) := Additive.ofMul (if h : v x ≠ 0 then Units.mk0 (v x) h else 1)
  have av (x : K) (hx : x ≠ 0) : ↑((a x).toMul) = v x := by
    simp [a, hx]
  have hl : LinearIndependent ℤ (a ∘ t) := by
    apply Fintype.linearIndependent_iff.mpr
    intro m hm i
    have h : (∏ j, (a (t j)).toMul ^ m j) = 1 := by
      apply Additive.ofMul.injective
      simpa only [ofMul_prod, ofMul_zpow, Function.comp_apply,
        ofMul_toMul, ofMul_one] using hm
    have h' := congrArg (Units.coeHom Γ) h
    simp only [map_prod, Units.coeHom_apply, Units.val_zpow_eq_zpow_val, av _ (ht _),
      Units.val_one] at h'
    exact congrFun (hind _ h') i
  let B := Module.Basis.span hl
  let : Module.Injective ℤ C := (Module.Baer.of_divisible C).injective
  obtain ⟨f,hf⟩ := Module.Injective.out
    (Submodule.subtype _) (Submodule.injective_subtype _) (B.constr ℤ b)
  refine ⟨⟨fun x => algebraMap C K (f (a x)), ?_, ?_, ?_⟩, ?_⟩
  · intro x y hx hy
    have ha : a (x*y) = a x + a y := by
      apply Additive.toMul.injective
      apply Units.ext
      simp only [toMul_add, Units.val_mul, av _ hx, av _ hy, av _ (mul_ne_zero hx hy),
        map_mul]
    rw [ha, map_add, map_add]
  · intro x y h
    simp only [a, h]
  · intro x hx
    exact H.unit _ (fun h => hx (by rw [h,map_zero]))
  · intro j
    have h := hf (B j)
    rw [Module.Basis.constr_basis] at h
    simp only [B, Submodule.subtype_apply, Module.Basis.coe_span_apply, Function.comp_apply] at h
    exact congrArg _ h

theorem coordinate_weight (t : τ → K) (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0)
    (i : τ) : ∃ χ : Weight v, χ.w (t i) = 1 ∧ ∀ j, j ≠ i → χ.w (t j) = 0 := by
  classical
  obtain ⟨χ,h⟩ := extendWeight H t ht hind (fun j => if j = i then 1 else 0)
  exact ⟨χ, by simp [h], fun j hj => by simp [h,hj]⟩

theorem detecting_weight (z : K) (hz : z ≠ 0) (hn : v z ≠ 1) :
    ∃ χ : Weight v, χ.w z = 1 := by
  have hi : ∀ m : Unit → ℤ, (∏ j, v z ^ m j) = 1 → m = 0 := by
    intro m hm
    funext j
    cases j
    simp only [Fintype.prod_unique] at hm
    exact (zpow_eq_one_iff_right₀ zero_le hn).mp hm
  obtain ⟨χ,h,_⟩ := coordinate_weight H (fun _ : Unit => z) (fun _ => hz) hi ()
  exact ⟨χ,h⟩

end
end TarskiAx
