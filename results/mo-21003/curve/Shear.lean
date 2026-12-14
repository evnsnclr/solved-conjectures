import Descent
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Monic projection by a rational shear -/
open Polynomial
namespace MO21003
noncomputable section

variable {R : Type*} [CommRing R]

def PlaneDegreeLE (p : R[X][X]) (d : ℕ) : Prop :=
  ∀ i j, (p.coeff i).coeff j ≠ 0 → i+j ≤ d

namespace PlaneDegreeLE
variable {p q : R[X][X]} {d e : ℕ}
theorem add (hp : PlaneDegreeLE p d) (hq : PlaneDegreeLE q d) : PlaneDegreeLE (p+q) d := by
  intro i j h
  rw [coeff_add,coeff_add] at h
  by_contra hn
  exact h (by rw [not_not.mp (mt (hp i j) hn),not_not.mp (mt (hq i j) hn),add_zero])

theorem neg (hp : PlaneDegreeLE p d) : PlaneDegreeLE (-p) d := by
  intro i j hij
  exact hp i j (by simpa using hij)

theorem mul (hp : PlaneDegreeLE p d) (hq : PlaneDegreeLE q e) :
    PlaneDegreeLE (p*q) (d+e) := by
  intro i j h
  rw [coeff_mul,finsetSum_coeff] at h
  obtain ⟨⟨a,b⟩,hab,h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h₁
  obtain ⟨⟨c,l⟩,hcl,h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  have h3 := hp a c (left_ne_zero_of_mul h₂)
  have h4 := hq b l (right_ne_zero_of_mul h₂)
  simp only [Finset.mem_antidiagonal] at hab hcl
  omega

theorem cst (r : R) : PlaneDegreeLE (C (C r)) 0 := by
  intro i j
  cases i <;> cases j <;> simp

theorem vertical : PlaneDegreeLE (R := R) X 1 := by
  intro i j
  by_cases hi : i = 1
  · subst i
    cases j <;> simp [coeff_one]
  · simp [coeff_X, Ne.symm hi]

theorem horizontal : PlaneDegreeLE (R := R) (C X) 1 := by
  intro i j
  cases i <;> simp [coeff_X]
  rintro rfl _
  exact le_rfl

theorem pow (hp : PlaneDegreeLE p 1) (n : ℕ) : PlaneDegreeLE (p^n) n := by
  induction n with
  | zero => simpa using (cst (R := R) 1)
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem natDegree_le [Nontrivial R] (hp : PlaneDegreeLE p d) (i : ℕ) (hi : p.coeff i ≠ 0) :
    i + (p.coeff i).natDegree ≤ d := hp _ _ (leadingCoeff_ne_zero.mpr hi)

end PlaneDegreeLE

def shear (c : ℚ) : Binary →+* ℚ[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X - C (C c) * X, X]

theorem shear_sum (c : ℚ) (f : Binary) :
    shear c f = ∑ m ∈ f.support, C (C (f.coeff m)) *
      ((C X - C (C c) * X)^m 0 * X^m 1) := by
  conv => lhs; rw [f.as_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold shear
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two]
  rfl

theorem plane_le {f : Binary} {m : Fin 2 →₀ ℕ} (h : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  have ht := MvPolynomial.le_totalDegree h
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at ht

theorem shear_degree (c : ℚ) (f : Binary) : PlaneDegreeLE (shear c f) f.totalDegree := by
  rw [shear_sum]
  intro i j h
  rw [finsetSum_coeff,finsetSum_coeff] at h
  obtain ⟨m,hm,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ : PlaneDegreeLE (C X - C (C c) * X) 1 := by
    rw [sub_eq_add_neg]
    exact PlaneDegreeLE.horizontal.add ((PlaneDegreeLE.cst c).mul PlaneDegreeLE.vertical).neg
  have hs := (PlaneDegreeLE.cst (f.coeff m)).mul
    ((h₁.pow (m 0)).mul (PlaneDegreeLE.vertical.pow (m 1)))
  have ht := hs i j hh
  rw [zero_add] at ht
  exact ht.trans (plane_le hm)

def leadingSlice (f : Binary) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X^m 0 else 0

theorem leadingSlice_ne {f : Binary} (hf : f ≠ 0) : leadingSlice f ≠ 0 := by
  obtain ⟨m,hm,hd⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hf)
    (fun x => x.sum fun _ e => e)
  change f.totalDegree = _ at hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
  have hv : (leadingSlice f).coeff (m 0) = f.coeff m := by
    rw [leadingSlice,finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
    · rw [ite_eq_left hd.symm, coeff_C_mul_X_pow,ite_eq_left rfl]
    intro m' _ hn
    split
    next he =>
      have hh : m' 0 ≠ m 0 := by
        intro h
        apply hn
        ext i
        fin_cases i
        · exact h
        · exact (show m' 1 = m 1 by omega)
      simp [Ne.symm hh]
    next => simp
  intro he
  rw [he,coeff_zero] at hv
  exact MvPolynomial.mem_support_iff.mp hm hv.symm

theorem leadingSlice_eval (f : Binary) (c : ℚ) :
    ((shear c f).coeff f.totalDegree).eval 0 = (leadingSlice f).eval (-c) := by
  rw [← coe_evalRingHom,← coeff_map, shear_sum,leadingSlice,Polynomial.map_sum,finsetSum_coeff,eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X, coe_evalRingHom, eval_X,eval_C, map_zero,zero_sub,← neg_mul,
    ← map_neg, mul_pow]
  rw [← map_pow, mul_assoc (C ((-c)^m 0)),← pow_add,← mul_assoc,← map_mul,coeff_C_mul_X_pow]
  by_cases h : m 0 + m 1 = f.totalDegree
  · rw [ite_eq_left h,ite_eq_left h.symm,eval_mul,eval_C,eval_pow,eval_X]
  · simp [h,Ne.symm h]

theorem exists_shear {f : Binary} (hf : f ≠ 0) :
    ∃ c μ : ℚ, μ ≠ 0 ∧ (shear c f).natDegree = f.totalDegree ∧
      (shear c f).coeff f.totalDegree = C μ := by
  obtain ⟨u,hu⟩ := (finite_setOfPred_isRoot (leadingSlice_ne hf)).exists_notMem
  have hv : ((shear (-u) f).coeff f.totalDegree).eval 0 ≠ 0 := by
    rw [leadingSlice_eval, neg_neg]
    exact hu
  have hl : (shear (-u) f).coeff f.totalDegree ≠ 0 := by
    intro he
    exact hv (he ▸ eval_zero)
  have hd := (shear_degree (-u) f).natDegree_le _ hl
  refine ⟨-u,_,hv,le_antisymm ?_ (le_natDegree_of_ne_zero hl),?_⟩
  · have h := (shear_degree (-u) f).natDegree_le _
      (leadingCoeff_ne_zero.mpr (show shear (-u) f ≠ 0 from by
        intro he
        rw [he,coeff_zero] at hl
        contradiction))
    exact (Nat.le_add_right _ _).trans h
  · rw [eq_C_of_natDegree_eq_zero (by omega : ((shear (-u) f).coeff f.totalDegree).natDegree = 0),
      eval_C]

end
end MO21003
#print axioms MO21003.shear_degree
