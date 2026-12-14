import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Hom

/-!
# The character on a one-dimensional kernel

Multiplication by any element of the source preserves the kernel ideal,
so it acts on that line by a scalar. The scalar is unique even when the
kernel has square zero.
-/

namespace MO21003

/-- Multiplication on the one-dimensional kernel of a surjection
defines a character on its source. -/
theorem residual_character {K A U : Type*} [Field K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [CommRing U] [Algebra K U]
    (q : A →ₐ[K] U) (hq : Function.Surjective q)
    (hd : Module.finrank K A = Module.finrank K U + 1) :
    ∃ φ : A →ₐ[K] K, ∀ a i : A, q i = 0 → a * i = (φ a) • i := by
  have hker : Module.finrank K (LinearMap.ker q.toLinearMap) = 1 := by
    have h := q.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hq, finrank_top, hd] at h
    exact Nat.add_left_cancel h
  obtain ⟨v, hv, span⟩ := finrank_eq_one_iff'.mp hker
  have hv0 : v.val ≠ 0 := Subtype.coe_injective.ne hv
  have hqv : q v.val = 0 := v.property
  have line (i : A) (hi : q i = 0) : ∃ c : K, c • v.val = i := by
    obtain ⟨c, hc⟩ := span ⟨i, hi⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose χ hχ using fun a : A => line (a * v.val) (by rw [map_mul, hqv, mul_zero])
  have action (a i : A) (hi : q i = 0) : a * i = χ a • i := by
    obtain ⟨c, rfl⟩ := line i hi
    rw [mul_smul_comm, ← hχ, smul_comm]
  let φ : A →ₐ[K] K :=
    { toFun := χ
      map_zero' := by
        apply (smul_left_inj hv0).mp
        rw [hχ, zero_mul, zero_smul]
      map_one' := by
        apply (smul_left_inj hv0).mp
        rw [hχ, one_mul, one_smul]
      map_add' a b := by
        apply (smul_left_inj hv0).mp
        rw [hχ, add_mul, add_smul, hχ, hχ]
      map_mul' a b := by
        apply (smul_left_inj hv0).mp
        rw [hχ, mul_assoc, action a _ (by rw [map_mul, hqv, mul_zero]), mul_smul, hχ b]
      commutes' c := by
        apply (smul_left_inj hv0).mp
        rw [hχ, ← Algebra.smul_def]
        rfl }
  exact ⟨φ, action⟩

end MO21003

#print axioms MO21003.residual_character
