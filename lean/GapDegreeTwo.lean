import GapCases

/-!
# Additive constants on fixed slopes

The coefficient-dependent bound M for roots of the dehomogenized binary form
only contributes log M.  Each rational slope therefore retains the coefficient
20 in front of log b, including the zero locus of its own exceptional form.
-/

namespace Gap364.Degree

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
    ∃ C : ℝ, ∀ n t b : ℕ, 0 < n → 0 < t → t ≤ b → 2 ≤ b →
      MvPolynomial.eval ![(n : ℚ), (t : ℚ)] P = 0 →
      Real.log n ≤ Real.log b + C := by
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
  refine ⟨Real.log M, ?_⟩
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
    _ = Real.log b + Real.log M := add_comm _ _

/-- The constant may depend on q. Only finitely many directions will be
required for the exceptional ternary form. -/
theorem fixed_bound (hs : Gap364.SlopeEstimate) (q : ℚ) :
    ∃ C : ℝ, ∀ n a b : ℕ, Near n a b → (a : ℚ) / b = q →
      Real.log n ≤ 20 * Real.log b + C := by
  by_cases hq : 0 < q ∧ q < 1
  · obtain ⟨r,m,hr,hrm,par⟩ := ratio_param q hq.1 hq.2
    obtain ⟨_,P,hp,hd,C,hC⟩ := hs r m hr hrm
    obtain ⟨C₁,h₁⟩ := exceptional_two P hp hd
    refine ⟨max C₁ C, ?_⟩
    intro n a b h hq'
    obtain ⟨t,ht,ha,hb⟩ := par a b h.ha h.hab hq'
    subst a
    subst b
    by_cases exc : eval ![(n : ℚ), (t : ℚ)] P = 0
    · have htm := Nat.le_mul_of_pos_left t (hr.trans hrm)
      have hl := Real.log_natCast_nonneg (m*t)
      have hm : Real.log ((m*t : ℕ) : ℝ) ≤ 20 * Real.log ((m*t : ℕ) : ℝ) := by
        linarith only [hl]
      exact (h₁ n t (m*t) h.hn ht htm h.hb exc).trans
        (add_le_add hm (le_max_left _ _))
    · exact (hC n t h exc).trans (add_le_add (le_refl _) (le_max_right _ _))
  · refine ⟨0, ?_⟩
    intro n a b h he
    have ha := h.ha
    have hab := h.hab
    have hb : (0 : ℚ) < b := by exact_mod_cast (ha.trans hab)
    apply False.elim
    apply hq
    rw [← he]
    exact ⟨div_pos (by positivity) hb, (div_lt_one hb).mpr (by exact_mod_cast hab)⟩

end Gap364.Degree

#print axioms Gap364.Degree.exceptional_two
#print axioms Gap364.Degree.fixed_bound
