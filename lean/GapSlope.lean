import GapBase
import Mathlib.Algebra.MvPolynomial.Funext

/-!
Binary exceptional loci and the integral parameter of a fixed rational direction.
Only elementary polynomial and rational arithmetic enter these two reductions.
-/

namespace Gap364

open MvPolynomial

private theorem slope_scale {d : ℕ} {P : MvPolynomial (Fin 2) ℚ}
    (hd : P.IsHomogeneous d) (x y : ℚ) (hy : y ≠ 0) :
    eval ![x, y] P = y ^ d * eval ![x / y, 1] P := by
  have hxy : (![x, y] : Fin 2 → ℚ) = fun i => y * (![x / y, 1] : Fin 2 → ℚ) i := by
    funext i
    fin_cases i
    · change x = y * (x / y)
      field_simp
    · change y = y * 1
      rw [mul_one]
  rw [hxy, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hd.degree_eq_sum_deg_support hm]
  ring

/-- On a homogeneous binary zero locus with t nonzero, n/t is a root of a fixed
nonzero univariate polynomial. Its finitely many rational roots are bounded above. -/
theorem exceptional_two {d : ℕ} (P : MvPolynomial (Fin 2) ℚ) (hp : P ≠ 0)
    (hd : P.IsHomogeneous d) :
    ∃ K : ℝ, ∀ n t b : ℕ, 0 < n → 0 < t → t ≤ b → 2 ≤ b →
      MvPolynomial.eval ![(n : ℚ), (t : ℚ)] P = 0 →
      Real.log n ≤ K * Real.log b := by
  let F := (MvPolynomial.finSuccEquiv ℚ 1 P).map (eval ![(1 : ℚ)])
  have heval (x : ℚ) : F.eval x = eval ![x, (1 : ℚ)] P :=
    (MvPolynomial.eval_eq_eval_mv_eval' ![(1 : ℚ)] x P).symm
  have hf : F ≠ 0 := by
    intro hz
    apply hp
    refine MvPolynomial.funext_set (fun _ : Fin 2 => ({0} : Set ℚ)ᶜ)
      (fun _ => (Set.finite_singleton (0 : ℚ)).infinite_compl) ?_
    intro x hx
    have hx1 : x 1 ≠ 0 := hx 1 (Set.mem_univ _)
    have hvec : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [map_zero, hvec, slope_scale hd _ _ hx1, ← heval, hz, Polynomial.eval_zero, mul_zero]
  obtain ⟨A, hA⟩ := F.exists_max_root hf
  let M : ℝ := max 1 (A : ℝ)
  have hm : 1 ≤ M := le_max_left _ _
  have hmpos : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log M / Real.log 2 + 1, ?_⟩
  intro n t b hn ht htb hb he
  have htq : (t : ℚ) ≠ 0 := by positivity
  have hr : F.IsRoot ((n : ℚ) / t) := by
    rw [Polynomial.IsRoot.def, heval]
    rw [slope_scale hd _ _ htq] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ htq)
  have hnr : (n : ℝ) / t ≤ (A : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr (hA _ hr)
  have hnM : (n : ℝ) ≤ M * b := by
    have hnt : (n : ℝ) ≤ M * t :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mp (hnr.trans (le_max_right _ _))
    exact hnt.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast htb) hmpos.le)
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  calc
    Real.log n ≤ Real.log (M * b) := Real.log_le_log (by positivity) hnM
    _ = Real.log M + Real.log b := Real.log_mul hmpos.ne' hbpos.ne'
    _ ≤ (Real.log M / Real.log 2 + 1) * Real.log b := by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hbR)
        (div_nonneg (Real.log_nonneg hm) hlog.le)
      rw [div_mul_cancel₀ _ hlog.ne'] at hmul
      rw [add_mul, one_mul]
      exact add_le_add_left hmul _

/-- A fixed slope in (0,1) has one primitive positive integral direction. -/
theorem ratio_param (q : ℚ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ r m : ℕ, 0 < r ∧ r < m ∧
      ∀ a b : ℕ, 0 < a → a < b → (a : ℚ) / b = q →
      ∃ t : ℕ, 0 < t ∧ a = r*t ∧ b = m*t := by
  have hn : 0 < q.num := Rat.num_pos.mpr h0
  have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hn.le
  have hq : (q.num.natAbs : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, hnat, q.num_div_den]
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hlt : (q.num.natAbs : ℚ) < q.den :=
    (div_lt_one hden).mp (hq.trans_lt h1)
  refine ⟨q.num.natAbs, q.den, by omega, by exact_mod_cast hlt, ?_⟩
  intro a b ha hab he
  have hb : 0 < b := lt_trans ha hab
  have hmul : a * q.den = q.num.natAbs * b := by
    have h := (div_eq_div_iff (by positivity : (b : ℚ) ≠ 0) hden.ne').mp
      (he.trans hq.symm)
    exact_mod_cast h
  have hd : q.den ∣ b := by
    apply q.reduced.symm.dvd_of_dvd_mul_left
    rw [← hmul]
    exact dvd_mul_left q.den a
  obtain ⟨t, hbt⟩ := hd
  refine ⟨t, Nat.pos_of_ne_zero ?_, ?_, hbt⟩
  · intro ht
    simp [ht] at hbt
    omega
  · apply Nat.eq_of_mul_eq_mul_right q.den_pos
    rw [hmul, hbt]
    ring

end Gap364
