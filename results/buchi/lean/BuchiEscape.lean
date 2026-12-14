import BuchiFinish
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation

/-!
# Escaping a homogeneous exceptional polynomial by translation

A nonzero homogeneous form of degree `d` that vanishes on the coefficient
vectors of all length-27 counterexamples leaves only finitely many
counterexamples of length `2d + 27`. The remaining ones are handled by
`Buchi.of_finite_badPairs`.
-/

set_option autoImplicit false

namespace Buchi

noncomputable section

open MvPolynomial

variable {P : MvPolynomial (Fin 3) ℚ} {d : ℕ}

/-- Multiplying by the first coordinate ensures the nonvanishing witness
can be normalized into the chart with leading coefficient one. -/
private lemma chart_nonzero (hP : P ≠ 0) (hhom : P.IsHomogeneous d) :
    ∃ t a : ℚ, eval ![1, 2 * t, t ^ 2 + a] P ≠ 0 := by
  have hex : ∃ v : Fin 3 → ℚ, eval v (X 0 * P) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 3)) hP
      (((isHomogeneous_X ℚ 0).mul hhom).eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨v, hv⟩ := hex
  rw [map_mul, eval_X] at hv
  have h0 : v 0 ≠ 0 := left_ne_zero_of_mul hv
  let w := (v 0)⁻¹ • v
  have hw : eval w P ≠ 0 := by
    rw [show w = (v 0)⁻¹ • v from rfl, OAI.NumberTheory.ABC.Curve.eval_smul hhom]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (right_ne_zero_of_mul hv)
  let t := w 1 / 2
  refine ⟨t, w 2 - t ^ 2, ?_⟩
  have hvec : ![1, 2 * t, t ^ 2 + (w 2 - t ^ 2)] = w := by
    funext i
    fin_cases i
    · change 1 = (v 0)⁻¹ * v 0
      exact (inv_mul_cancel₀ h0).symm
    · change 2 * (w 1 / 2) = w 1
      ring
    · change t ^ 2 + (w 2 - t ^ 2) = w 2
      ring
  rwa [hvec]

private def specialize (P : MvPolynomial (Fin 3) ℚ) (t a : Polynomial ℚ) : Polynomial ℚ :=
  eval₂ Polynomial.C ![1, Polynomial.C 2 * t, t ^ 2 + a] P

private lemma eval_specialize (P : MvPolynomial (Fin 3) ℚ) (t a : Polynomial ℚ) (u : ℚ) :
    (specialize P t a).eval u = eval ![1, 2 * t.eval u, (t.eval u) ^ 2 + a.eval u] P := by
  have hC : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id (ℚ) := by
    ext c
    simp
  unfold specialize
  rw [← Polynomial.coe_evalRingHom, hom_eval₂, hC, eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma specialize_degree (hhom : P.IsHomogeneous d) (a : ℚ) :
    (specialize P Polynomial.X (Polynomial.C a)).natDegree ≤ d * 2 := by
  let v : Fin 3 → Polynomial ℚ := ![1, Polynomial.C 2 * Polynomial.X,
    Polynomial.X ^ 2 + Polynomial.C a]
  have hv (i : Fin 3) : (v i).natDegree ≤ 2 := by
    fin_cases i
    · change (1 : Polynomial ℚ).natDegree ≤ 2
      simp
    · change (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree ≤ 2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · change ((Polynomial.X : Polynomial ℚ) ^ 2 + Polynomial.C a).natDegree ≤ 2
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  change (eval₂ Polynomial.C v P).natDegree ≤ d * 2
  rw [eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hhom (mem_support_iff.mp hm)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [← hdeg, Finsupp.degree_apply, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le_of_le _ (hv i)

/-- At a fixed offset `a`, a long enough block forces the whole translated
parabola to lie in the zero set of the exceptional polynomial. -/
private lemma vanish_along_parabola (hhom : P.IsHomogeneous d)
    (hbad : ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1, 2 * (x : ℚ), (x : ℚ) ^ 2 + (a : ℚ)] P = 0)
    {x a : ℤ} (h : (x, a) ∈ badPairs (d * 2 + 27)) (t : ℚ) :
    eval ![1, 2 * t, t ^ 2 + (a : ℚ)] P = 0 := by
  let q := specialize P Polynomial.X (Polynomial.C (a : ℚ))
  let f (i : Fin (d * 2 + 1)) : ℚ := ((x + (i.val : ℤ) : ℤ) : ℚ)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Int.ofNat_inj.mp (Int.add_left_cancel (Int.cast_injective hij)))
  have hq : q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj ?_ ?_
    · intro i
      have hi : i.val ≤ d * 2 := Nat.le_of_lt_succ i.isLt
      simpa only [q, eval_specialize, Polynomial.eval_X, Polynomial.eval_C, f] using
        hbad _ _ (mem_badPairs_shift h hi)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (specialize_degree hhom _)
  simpa only [q, eval_specialize, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
    using congrArg (Polynomial.eval t) hq

/-- Both factors `y + x` and `y - x` divide the nonzero offset. -/
theorem natAbs_le_of_square_offset {x a : ℤ} (ha : a ≠ 0) (hsq : IsSquare (x ^ 2 + a)) :
    x.natAbs ≤ a.natAbs := by
  obtain ⟨y, hy⟩ := hsq
  have hfactor : a = (y - x) * (y + x) := by
    rw [mul_comm, ← sq_sub_sq, sq y, ← hy]
    ring
  have hminus := Int.natAbs_le_of_dvd_ne_zero (show y - x ∣ a from ⟨_, hfactor⟩) ha
  have hplus := Int.natAbs_le_of_dvd_ne_zero (show y + x ∣ a from ⟨_, hfactor.trans (mul_comm _ _)⟩) ha
  omega

/-- For every positive length, finitely many offsets suffice for finiteness
of all pairs, by the factorization at the first position. -/
theorem finite_badPairs_of_finite_offsets {N : ℕ} (hN : 1 ≤ N)
    (h : (Prod.snd '' badPairs N).Finite) : (badPairs N).Finite := by
  refine Set.Finite.of_finite_fibers Prod.snd h ?_
  intro a _
  refine ((Set.finite_Icc (-(a.natAbs : ℤ)) (a.natAbs : ℤ)).prod
    (Set.finite_singleton a)).subset ?_
  rintro ⟨x, b⟩ ⟨hxb, hb⟩
  change b = a at hb
  subst b
  have hsq : IsSquare (x ^ 2 + a) := by
    simpa using hxb.2 0 (Finset.mem_range.mpr hN)
  have hx := natAbs_le_of_square_offset hxb.1 hsq
  exact ⟨⟨by omega, by omega⟩, rfl⟩

/-- If the coefficient vectors of all nontrivial 27-blocks lie on one
proper homogeneous hypersurface, there are only finitely many nontrivial
`(d * 2 + 27)`-blocks. -/
theorem finite_badPairs_of_polynomial_escape (hP : P ≠ 0) (hhom : P.IsHomogeneous d)
    (hbad : ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1, 2 * (x : ℚ), (x : ℚ) ^ 2 + (a : ℚ)] P = 0) :
    (badPairs (d * 2 + 27)).Finite := by
  obtain ⟨t, b, htb⟩ := chart_nonzero hP hhom
  let r := specialize P (Polynomial.C t) Polynomial.X
  have hr : r ≠ 0 := by
    intro hr
    apply htb
    simpa only [r, eval_specialize, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      using congrArg (Polynomial.eval b) hr
  have hf : {a : ℤ | r.IsRoot (a : ℚ)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hr).preimage (Int.cast_injective (α := ℚ)).injOn
  apply finite_badPairs_of_finite_offsets (by omega)
  refine hf.subset ?_
  rintro _ ⟨⟨x, a⟩, hx, rfl⟩
  change r.eval (a : ℚ) = 0
  simpa only [r, eval_specialize, Polynomial.eval_C, Polynomial.eval_X] using
    vanish_along_parabola hhom hbad hx t

/-- Escape the hypersurface first, then use the finite-pair shift argument. -/
theorem of_polynomial_escape (hP : P ≠ 0) (hhom : P.IsHomogeneous d)
    (hbad : ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1, 2 * (x : ℚ), (x : ℚ) ^ 2 + (a : ℚ)] P = 0) :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  of_finite_badPairs (N := d * 2 + 27) (by omega)
    (finite_badPairs_of_polynomial_escape hP hhom hbad)

end

end Buchi
