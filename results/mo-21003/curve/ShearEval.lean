import Shear

/-! # Evaluation after a rational shear -/
open Polynomial

namespace MO21003
noncomputable section
variable {L : Type*} [Field L] [Algebra ℚ L]

theorem shear_eval (x y : L) (c : ℚ) (f : Binary) :
    (shear c f).eval₂ (aeval (R := ℚ) x).toRingHom y =
      MvPolynomial.aeval ![x - algebraMap ℚ L c * y, y] f := by
  let φ := eval₂RingHom (aeval (R := ℚ) x).toRingHom y
  have h : φ.comp (shear c) =
      (MvPolynomial.aeval ![x - algebraMap ℚ L c * y, y] : Binary →ₐ[ℚ] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ, shear]
    · intro i
      fin_cases i <;> simp [φ, shear]
  exact DFunLike.congr_fun h f

theorem shear_eval_hom (ρ : Binary →+* L) (c : ℚ) (P : Binary) :
    (shear c P).eval₂ (aeval (R := ℚ) (ρ (MvPolynomial.X 0) +
      algebraMap ℚ L c * ρ (MvPolynomial.X 1))).toRingHom (ρ (MvPolynomial.X 1)) = ρ P := by
  rw [shear_eval, add_sub_cancel_right]
  have h : (MvPolynomial.aeval ![ρ (MvPolynomial.X 0), ρ (MvPolynomial.X 1)] :
      Binary →ₐ[ℚ] L).toRingHom = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (Subsingleton.elim
        (((MvPolynomial.aeval ![ρ (MvPolynomial.X 0), ρ (MvPolynomial.X 1)] :
          Binary →ₐ[ℚ] L).toRingHom).comp MvPolynomial.C) (ρ.comp MvPolynomial.C)) a
    · intro i
      fin_cases i <;> simp
  exact DFunLike.congr_fun h P

end
end MO21003
#print axioms MO21003.shear_eval_hom
