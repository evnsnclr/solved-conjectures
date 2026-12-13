import GapBase

/-!
A homogeneous ternary exceptional polynomial controls the size of the first
coordinate away from finitely many rational slopes. The argument strips off
the lowest first-variable power. An integer root then forces the residual
constant term, after clearing a single fixed denominator, to be a multiple
of the root. The original degree bounds the degree of this residual
coefficient. Constants from clearing denominators and bounding the coefficient
on the unit box contribute only an additive term after taking logarithms.
Positivity and the interval conditions are all we use from Near.
-/

namespace Gap364.Degree
open MvPolynomial

private theorem clear_values {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ f : σ → ℕ,
      ∃ z : ℤ, (D : ℚ) * eval (fun i => (f i : ℚ)) P = (z : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      refine ⟨c.den, c.pos, fun _ => ⟨c.num, ?_⟩⟩
      rw [eval_C, Rat.den_mul_eq_num]
  | add P Q ihP ihQ =>
      obtain ⟨D, hD, a⟩ := ihP
      obtain ⟨E, hE, b⟩ := ihQ
      refine ⟨D * E, Nat.mul_pos hD hE, ?_⟩
      intro f
      obtain ⟨x, hx⟩ := a f
      obtain ⟨y, hy⟩ := b f
      refine ⟨(E : ℤ) * x + (D : ℤ) * y, ?_⟩
      rw [map_add]
      push_cast
      rw [← hx, ← hy]
      ring
  | mul_X P i ih =>
      obtain ⟨D, hD, a⟩ := ih
      refine ⟨D, hD, ?_⟩
      intro f
      obtain ⟨x, hx⟩ := a f
      refine ⟨x * (f i : ℤ), ?_⟩
      rw [map_mul, eval_X]
      push_cast
      rw [← mul_assoc, hx]

private theorem unit_box_bound {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ B : ℚ, ∀ f : σ → ℚ, (∀ i, |f i| ≤ 1) → |eval f P| ≤ B := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨|c|, fun _ _ => by rw [eval_C]⟩
  | add P Q ihP ihQ =>
      obtain ⟨B, hB⟩ := ihP
      obtain ⟨C, hC⟩ := ihQ
      refine ⟨B+C, fun f hf => ?_⟩
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (hB f hf) (hC f hf))
  | mul_X P i ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B, fun f hf => ?_⟩
      rw [map_mul, eval_X, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf i)).trans (hB f hf)

private theorem binary_scale {d : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (hh : Q.IsHomogeneous d) (x y : ℚ) (hy : y ≠ 0) :
    eval ![x,y] Q = y^d * eval ![x/y,1] Q := by
  have hf : ![x,y] = (fun i => y * (![x/y,1] : Fin 2 → ℚ) i) := by
    funext i
    fin_cases i
    · change x = y * (x/y)
      field_simp
    · change y = y * 1
      rw [mul_one]
  rw [hf, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hh.degree_eq_sum_deg_support hm]
  ring

private theorem finite_chart {d : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (hq : Q ≠ 0) (hh : Q.IsHomogeneous d) :
    Set.Finite {x : ℚ | eval ![x,1] Q = 0} := by
  let F := (MvPolynomial.finSuccEquiv ℚ 1 Q).map (eval ![(1 : ℚ)])
  have hF (x : ℚ) : eval ![x,1] Q = F.eval x :=
    MvPolynomial.eval_eq_eval_mv_eval' ![(1 : ℚ)] x Q
  have hne : F ≠ 0 := by
    intro h
    have hzero : Q * X 1 = 0 := by
      apply (hh.mul (isHomogeneous_X ℚ (1 : Fin 2))).eq_zero_of_forall_eval_eq_zero
      intro f
      rw [map_mul, eval_X]
      by_cases h1 : f 1 = 0
      · rw [h1, mul_zero]
      have he : f = ![f 0,f 1] := by
        funext i
        fin_cases i <;> rfl
      have hq0 : eval ![f 0,f 1] Q = 0 := by
        rw [binary_scale hh _ _ h1, hF, h, Polynomial.eval_zero, mul_zero]
      have : eval f Q = 0 := (congrArg (fun g => eval g Q) he).trans hq0
      rw [this, zero_mul]
    apply hq
    ext m
    rw [← coeff_mul_X m 1 Q, hzero]
    simp
  apply (Polynomial.finite_setOfPred_isRoot hne).subset
  intro x hx
  exact (hF x).symm.trans hx

private theorem cleared_remainder (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n a b : ℕ,
       (F.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) = 0 →
       ∃ z : ℤ, (D : ℚ) * eval ![(a : ℚ),(b : ℚ)] (F.coeff 0) = (n : ℚ) * z := by
  let W := (MvPolynomial.finSuccEquiv ℚ 2).symm F.divX
  obtain ⟨D, hD, hW⟩ := clear_values W
  refine ⟨D, hD, ?_⟩
  intro n a b h
  obtain ⟨z, hz⟩ := hW ![n,a,b]
  have hcast : (fun i => (![n,a,b] i : ℚ)) = ![(n : ℚ),(a : ℚ),(b : ℚ)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcast] at hz
  have hW' : eval ![(n : ℚ),(a : ℚ),(b : ℚ)] W =
      (F.divX.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) := by
    have h0 := MvPolynomial.eval_eq_eval_mv_eval' ![(a : ℚ),(b : ℚ)] (n : ℚ) W
    rw [show MvPolynomial.finSuccEquiv ℚ 2 W = F.divX from
      (MvPolynomial.finSuccEquiv ℚ 2).apply_symm_apply _] at h0
    exact h0
  rw [hW'] at hz
  rw [← Polynomial.X_mul_divX_add F, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] at h
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, ← hz]
  have hcoeff : eval ![(a : ℚ),(b : ℚ)] (F.coeff 0) =
      -((n : ℚ) * (F.divX.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ)) := by
    linarith only [h]
  rw [hcoeff]
  ring

private theorem smallest_coefficient {d : ℕ} (P : MvPolynomial (Fin 3) ℚ)
    (hp : P ≠ 0) (hd : P.IsHomogeneous d) :
    ∃ (r : ℕ) (F : Polynomial (MvPolynomial (Fin 2) ℚ)),
      r ≤ d ∧ F.coeff 0 ≠ 0 ∧ (F.coeff 0).IsHomogeneous r ∧
      ∀ n a b : ℕ, 0 < n → eval ![(n : ℚ),(a : ℚ),(b : ℚ)] P = 0 →
        (F.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) = 0 := by
  classical
  let U := MvPolynomial.finSuccEquiv ℚ 2 P
  have hu : U.support.Nonempty := nonempty_support_finSuccEquiv hp
  let i := U.support.min' hu
  have hi : U.coeff i ≠ 0 := Polynomial.mem_support_iff.mp (Finset.min'_mem _ _)
  have hi' : i ≤ d := by
    have h1 := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P i hi
    have h2 := hd.totalDegree_le
    omega
  have hdiv : Polynomial.X ^ i ∣ U := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    by_contra hne
    have hle : i ≤ j := Finset.min'_le _ _ (Polynomial.mem_support_iff.mpr hne)
    exact (not_le_of_gt hj) hle
  obtain ⟨F, hF⟩ := hdiv
  have hc : F.coeff 0 = U.coeff i := by
    rw [hF]
    simpa only [zero_add] using (Polynomial.coeff_X_pow_mul F i 0).symm
  refine ⟨d-i, F, Nat.sub_le d i, by rwa [hc], ?_, ?_⟩
  · rw [hc]
    exact hd.finSuccEquiv_coeff_isHomogeneous i (d-i) (by omega)
  · intro n a b hn he
    have h0 : (U.map (eval ![(a : ℚ),(b : ℚ)])).eval (n : ℚ) = 0 :=
      (MvPolynomial.eval_eq_eval_mv_eval' ![(a : ℚ),(b : ℚ)] (n : ℚ) P).symm.trans he
    rw [hF, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_X_pow] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)

theorem exceptional_three {d : ℕ} (P : MvPolynomial (Fin 3) ℚ) (hp : P ≠ 0)
    (hd : P.IsHomogeneous d) :
    ∃ (C : ℝ) (s : Set ℚ), s.Finite ∧
      ∀ n a b : ℕ, Near n a b →
       MvPolynomial.eval ![(n : ℚ), (a : ℚ), (b : ℚ)] P = 0 →
       Real.log n ≤ (d : ℝ) * Real.log b + C ∨ (a : ℚ) / b ∈ s := by
  obtain ⟨r, F, hrd, hne, hh, hF⟩ := smallest_coefficient P hp hd
  obtain ⟨D, hD, hrem⟩ := cleared_remainder F
  obtain ⟨B, hB⟩ := unit_box_bound (F.coeff 0)
  obtain ⟨k, hk⟩ := exists_nat_ge ((D : ℚ) * B)
  refine ⟨Real.log ((k : ℝ) + 1), _, finite_chart hne hh, ?_⟩
  intro n a b h h0
  have hb : 0 < b := by have := h.hb; omega
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  have hn := h.hn
  by_cases hx : eval ![(a : ℚ)/b,1] (F.coeff 0) = 0
  · exact Or.inr hx
  left
  obtain ⟨z, hz⟩ := hrem n a b (hF n a b hn h0)
  rw [binary_scale hh _ _ hbq.ne'] at hz
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero, mul_zero] at hz
    exact (mul_ne_zero (by positivity) (mul_ne_zero (by positivity) hx)) hz
  have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
  have hz2 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast hz1
  have hbox : |eval ![(a : ℚ)/b,1] (F.coeff 0)| ≤ B := by
    apply hB
    intro j
    fin_cases j
    · change |(a : ℚ)/b| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one hbq).mpr (by exact_mod_cast h.hab.le)
    · change |(1 : ℚ)| ≤ 1
      simp
  have hnk : (n : ℚ) ≤ ((k : ℚ) + 1) * (b : ℚ)^d := by
    calc
      (n : ℚ) ≤ (n : ℚ) * |(z : ℚ)| := le_mul_of_one_le_right (by positivity) hz2
      _ = |(n : ℚ) * z| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℚ) from Nat.cast_nonneg n)]
      _ = ((D : ℚ) * |eval ![(a : ℚ)/b,1] (F.coeff 0)|) * (b : ℚ)^r := by
        rw [← hz, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (D : ℚ) from Nat.cast_nonneg D),
          abs_of_nonneg (pow_nonneg hbq.le _)]
        ring
      _ ≤ ((D : ℚ) * B) * (b : ℚ)^r := by gcongr
      _ ≤ (k : ℚ) * (b : ℚ)^r := by gcongr
      _ ≤ ((k : ℚ) + 1) * (b : ℚ)^d := by
        have hb1 : 1 ≤ (b : ℚ) := by exact_mod_cast hb
        exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (pow_le_pow_right₀ hb1 hrd) (by positivity) (by positivity)
  have hnr : (n : ℝ) ≤ ((k : ℝ) + 1) * (b : ℝ)^d := by exact_mod_cast hnk
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ)) hnr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_comm] at hlog
  exact hlog

end Gap364.Degree

#print axioms Gap364.Degree.exceptional_three
