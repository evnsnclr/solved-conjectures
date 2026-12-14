import ClearAdjoint
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Returning from the monic chart to plane polynomials -/
open Polynomial
namespace MO21003
noncomputable section

theorem normalized_shear {f : Binary} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    ∃ (c μ : ℚ) (p : ℚ[X][X]), μ ≠ 0 ∧ p.Monic ∧ 0 < p.natDegree ∧
      p.natDegree = f.totalDegree ∧ shear c f = C (C μ) * p ∧ PlaneDegreeLE p p.natDegree := by
  obtain ⟨c,μ,hμ,hd,he⟩ := exists_shear (f := f) (by simpa using hf 0)
  let p := C (C μ⁻¹) * shear c f
  have hp : p.natDegree = f.totalDegree := by
    unfold p
    rw [natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hμ)),hd]
  have hm : p.Monic := by
    change p.coeff p.natDegree = 1
    rw [hp]
    unfold p
    rw [coeff_C_mul,he,← map_mul,inv_mul_cancel₀ hμ,map_one]
  have hpos : f.totalDegree ≠ 0 :=
    fun h => hf _ (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h)
  refine ⟨c,μ,p,hμ,hm,hp.symm ▸ Nat.pos_of_ne_zero hpos,hp,?_,?_⟩
  · unfold p
    rw [← mul_assoc,← map_mul,← map_mul,mul_inv_cancel₀ hμ,map_one,map_one,one_mul]
  · rw [hp]
    simpa only [zero_add] using (PlaneDegreeLE.cst μ⁻¹).mul (shear_degree c f)

def linearX (c : ℚ) : Binary := MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1

def realize (c : ℚ) : ℚ[X][X] →+* Binary :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (linearX c)) (MvPolynomial.X 1)

theorem shear_realize (c : ℚ) (B : ℚ[X][X]) : shear c (realize c B) = B := by
  have he : (shear c).comp (realize c) = RingHom.id _ := by
    ext <;> simp [realize,linearX,shear]
  exact DFunLike.congr_fun he B

theorem realize_monomial (c a : ℚ) (i j : ℕ) :
    realize c (C (C a * X^j) * X^i) =
      MvPolynomial.C a * (linearX c)^j * MvPolynomial.X 1^i := by
  rw [map_mul,map_pow,realize,coe_eval₂RingHom,eval₂_C,eval₂_X,
    map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]

theorem realize_degree {B : ℚ[X][X]} {d : ℕ} (h : AdjointBound B d)
    (c : ℚ) (hne : B ≠ 0) : (realize c B).totalDegree + 3 ≤ d := by
  have hlead : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hd : 3 ≤ d := by have := h _ _ (leadingCoeff_ne_zero.mpr hlead); omega
  have hl : (linearX c).totalDegree ≤ 1 := by
    unfold linearX
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hp (j : ℕ) : (linearX c ^ j).totalDegree ≤ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih hl)
  have add_sum {ι : Type} {g : ι → Binary} {s : Finset ι}
      (hh : ∀ i ∈ s, (g i).totalDegree + 3 ≤ d) :
      (∑ i ∈ s, g i).totalDegree + 3 ≤ d := by
    refine Finset.sum_induction g (fun b => b.totalDegree + 3 ≤ d) ?_ (by simpa using hd) hh
    intro f g hf hg
    have := MvPolynomial.totalDegree_add f g
    omega
  rw [B.as_sum_range_C_mul_X_pow,map_sum]
  apply add_sum
  intro i _
  rw [(B.coeff i).as_sum_range_C_mul_X_pow,map_sum,Finset.sum_mul,map_sum]
  apply add_sum
  intro j _
  rw [realize_monomial]
  by_cases ha : (B.coeff i).coeff j = 0
  · simpa [ha] using hd
  have := h i j ha
  have hb := MvPolynomial.totalDegree_mul (MvPolynomial.C ((B.coeff i).coeff j)) (linearX c ^ j)
  rw [MvPolynomial.totalDegree_C] at hb
  have hv := MvPolynomial.totalDegree_mul
    (MvPolynomial.C ((B.coeff i).coeff j) * linearX c ^ j) (MvPolynomial.X (1 : Fin 2)^i)
  rw [MvPolynomial.totalDegree_X_pow] at hv
  have := hp j
  omega

end
end MO21003
#print axioms MO21003.realize_degree
#print axioms MO21003.normalized_shear
