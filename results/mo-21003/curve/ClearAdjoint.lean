import Shear
import TraceAdjoint
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Total degree of the trace adjoint and clearing the parameter -/
open Polynomial
namespace MO21003
noncomputable section
variable {k : Type*} [Field k]

def AdjointBound (B : k[X][X]) (d : ℕ) : Prop :=
  ∀ i j, (B.coeff i).coeff j ≠ 0 → i + j + 3 ≤ d

namespace AdjointBound
variable {B B' : k[X][X]} {d : ℕ}

theorem zero : AdjointBound (0 : k[X][X]) d := by
  intro i j
  simp

theorem add (h : AdjointBound B d) (h' : AdjointBound B' d) :
    AdjointBound (B+B') d := by
  intro i j he
  rw [coeff_add,coeff_add] at he
  by_contra hn
  exact he (by rw [not_not.mp (mt (h i j) hn),not_not.mp (mt (h' i j) hn),add_zero])

theorem sum {ι : Type*} {s : Finset ι} {g : ι → k[X][X]}
    (h : ∀ i ∈ s, AdjointBound (g i) d) :
    AdjointBound (∑ i ∈ s, g i) d :=
  Finset.sum_induction g (fun p => AdjointBound p d) (fun _ _ => add) zero h

theorem scale (h : AdjointBound B d) (c : k) :
    AdjointBound (C (C c)*B) d := by
  intro i j he
  rw [coeff_C_mul,coeff_C_mul] at he
  exact h _ _ (right_ne_zero_of_mul he)

theorem monomial (i j : ℕ) (a : k) (h : i+j+3 ≤ d) :
    AdjointBound (C (C a * X^j) * X^i) d := by
  intro l m he
  rw [coeff_C_mul_X_pow] at he
  split at he
  next h₁ =>
    rw [coeff_C_mul_X_pow] at he
    split at he
    next => omega
    next => contradiction
  next => simp at he

theorem degree_lt (h : AdjointBound B d) : B.degree < d := by
  by_cases hz : B = 0
  · simp [hz]
  have hc : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hz
  have hl := h _ _ (leadingCoeff_ne_zero.mpr hc)
  rw [degree_eq_natDegree hz]
  exact_mod_cast (show B.natDegree < d by omega)

end AdjointBound

theorem trace_adjoint_bound {q : k[X][X]} {m : ℕ → k[X]} {d : ℕ}
    (hq : PlaneDegreeLE q d) (hm : ∀ i j, i ≤ j+1 → (m i).coeff j = 0) :
    AdjointBound (traceAdjoint q m) d := by
  unfold traceAdjoint
  apply AdjointBound.sum
  intro l hl
  rw [Finset.mul_sum]
  apply AdjointBound.sum
  intro a ha
  rw [Finset.mem_range] at ha
  rw [mul_comm (X ^ _),← mul_assoc,← map_mul]
  intro i j he
  rw [coeff_C_mul_X_pow] at he
  split at he
  next hi =>
    rw [coeff_mul] at he
    obtain ⟨⟨b,c⟩,hbc,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have h₁ := hq l b (left_ne_zero_of_mul hc)
    have h₂ : ¬ a ≤ c+1 := fun h => right_ne_zero_of_mul hc (hm a c h)
    simp only [Finset.mem_antidiagonal] at hbc
    omega
  next => simp at he

def liftParameter (u : k) [Algebra ℚ k] : ℚ[X][X][X] →+* k[X][X] :=
  eval₂RingHom (mapRingHom (mapRingHom (algebraMap ℚ k))) (C (C u))

def LiftBound (Q : ℚ[X][X][X]) (d : ℕ) : Prop :=
  ∀ n, AdjointBound (Q.coeff n) d

theorem LiftBound.add {Q R : ℚ[X][X][X]} {d : ℕ} (h : LiftBound Q d) (h' : LiftBound R d) :
    LiftBound (Q+R) d := by
  intro n
  rw [coeff_add]
  exact (h n).add (h' n)

theorem LiftBound.scale {Q : ℚ[X][X][X]} {d : ℕ} (h : LiftBound Q d) (p : ℚ[X]) :
    LiftBound (p.map (C.comp C) * Q) d := by
  intro n
  rw [coeff_mul]
  apply AdjointBound.sum
  intro i _
  rw [coeff_map]
  exact (h _).scale _

variable [Algebra ℚ k] {u : k} {d : ℕ} {B B' : k[X][X]}

theorem liftParameter_coeff (u : k) (p : ℚ[X]) :
    liftParameter u (p.map (C.comp C)) = C (C (aeval u p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,hp,hq,map_add,map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,map_mul,map_pow,map_mul,map_pow,aeval_C,aeval_X]
    simp [liftParameter]

def Cleared (u : k) (B : k[X][X]) (d : ℕ) : Prop :=
  ∃ (D : ℚ[X]) (Q : ℚ[X][X][X]), aeval u D ≠ 0 ∧
    liftParameter u Q = C (C (aeval u D)) * B ∧ LiftBound Q d

theorem Cleared.zero : Cleared u 0 d := by
  refine ⟨1,0,by simp,by simp,fun n => ?_⟩
  rw [coeff_zero]
  exact AdjointBound.zero

theorem Cleared.add (ha : Cleared u B d) (hb : Cleared u B' d) : Cleared u (B+B') d := by
  obtain ⟨D,Q,hD,hQ,h₁⟩ := ha
  obtain ⟨E,R,hE,hR,h₂⟩ := hb
  refine ⟨D*E,_,by rw [map_mul]; exact mul_ne_zero hD hE,?_,(h₁.scale E).add (h₂.scale D)⟩
  rw [map_add,map_mul,map_mul,liftParameter_coeff,liftParameter_coeff,hQ,hR,
    map_mul,map_mul,map_mul]
  ring

theorem cleared_monomial (hu : IntermediateField.adjoin ℚ ({u} : Set k) = ⊤)
    {a : k} (ha : a ≠ 0) {i j : ℕ} (hd : i+j+3 ≤ d) :
    Cleared u (C (C a * X^j) * X^i) d := by
  obtain ⟨p,r,he⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ a).mp
    (show a ∈ IntermediateField.adjoin ℚ ({u} : Set k) by rw [hu]; trivial)
  have hr : aeval u r ≠ 0 := by intro hh; rw [hh,div_zero] at he; contradiction
  let m : ℚ[X][X] := C (C 1 * X^j) * X^i
  have hb : LiftBound (C m) d := by
    intro n
    rw [coeff_C]
    split
    · exact AdjointBound.monomial _ _ _ hd
    · exact AdjointBound.zero
  refine ⟨r,_,hr,?_,hb.scale p⟩
  have hp : liftParameter u (C m) = C (X^j) * X^i := by
    rw [liftParameter,coe_eval₂RingHom,eval₂_C]
    simp [m]
  rw [map_mul,liftParameter_coeff,hp,(div_eq_iff hr).mp he.symm,map_mul,map_mul,map_mul]
  ring

theorem AdjointBound.clear (h : AdjointBound B d)
    (hu : IntermediateField.adjoin ℚ ({u} : Set k) = ⊤) : Cleared u B d := by
  rw [B.as_sum_range_C_mul_X_pow]
  refine Finset.sum_induction _ (fun p => Cleared u p d) (fun _ _ => Cleared.add)
    Cleared.zero ?_
  intro i _
  rw [(B.coeff i).as_sum_range_C_mul_X_pow,map_sum,Finset.sum_mul]
  refine Finset.sum_induction _ (fun p => Cleared u p d) (fun _ _ => Cleared.add)
    Cleared.zero ?_
  intro j _
  by_cases he : (B.coeff i).coeff j = 0
  · rw [he,map_zero,zero_mul,map_zero,zero_mul]
    exact Cleared.zero
  exact cleared_monomial hu he (h i j he)

end
end MO21003
#print axioms MO21003.trace_adjoint_bound
#print axioms MO21003.AdjointBound.clear
