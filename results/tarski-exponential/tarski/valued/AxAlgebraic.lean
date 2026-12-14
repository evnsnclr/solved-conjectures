import AxCenters
import Mathlib.FieldTheory.AlgebraicClosure

/-! The maximal feasible field is algebraically closed, by induction on
algebraic degree. An element of the same simple extension cannot have larger
degree. Its critical points have strictly smaller degree. This permits
adjoining all elements of the extension at once. -/

namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

omit [CharZero C] [CharZero K] in
lemma simple_degree_bound (hx : IsIntegral A x) {z : K} (hz : z ∈ A⟮x⟯) :
    IsIntegral A z ∧ (minpoly A z).natDegree ≤ (minpoly A x).natDegree := by
  have hle : A⟮x⟯ ≤ algebraicClosure A K :=
    adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff'.mpr hx)
  have hi : IsIntegral A z := mem_algebraicClosure_iff'.mp (hle hz)
  have : FiniteDimensional A A⟮x⟯ := adjoin.finiteDimensional hx
  refine ⟨hi, ?_⟩
  rw [← adjoin.finrank hi, ← adjoin.finrank hx]
  exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)

theorem SaturatedEuler.contains_algebraic [IsAlgClosed K] (H : Scale C v)
    (h : SaturatedEuler χ A) (n : ℕ) (x : K) (hx : IsIntegral A x)
    (hxdeg : (minpoly A x).natDegree ≤ n) : x ∈ A := by
  induction n generalizing x with
  | zero => exact False.elim ((minpoly.natDegree_pos hx).not_ge hxdeg)
  | succ n ih =>
    apply h.by_adjoin h.base
    intro z hz
    by_cases ha : z ∈ A
    · exact Gets.mem ha
    obtain ⟨hi,hd⟩ := simple_degree_bound hx hz
    have hsep := (minpoly.irreducible hi).separable
    have hn := hsep.aeval_derivative_ne_zero (minpoly.aeval A z)
    apply gets_of_critical_points H (h.full H) ha _ (minpoly.aeval A z) hn
    intro b hb
    have he : (minpoly A z).derivative ≠ 0 := fun h => hn (by rw [h,map_zero])
    have hb' := minpoly.dvd A b hb
    have hbi := minpoly.ne_zero_iff.mp (ne_zero_of_dvd_ne_zero he hb')
    apply ih b hbi
    have hlt := natDegree_derivative_lt (minpoly.natDegree_pos hi).ne'
    exact Nat.le_of_lt_succ ((natDegree_le_of_dvd hb' he).trans_lt
      (hlt.trans_le (hd.trans hxdeg)))

theorem SaturatedEuler.eq_top [IsAlgClosed K] (H : Scale C v) (h : SaturatedEuler χ A) :
    A = ⊤ := by
  have halg (x : K) (hx : IsIntegral A x) : x ∈ A :=
    h.contains_algebraic H _ x hx le_rfl
  have ha : algebraicClosure A K = ⊥ := by
    apply bot_unique
    intro x hx
    exact mem_bot.mpr ⟨⟨x, halg x (mem_algebraicClosure_iff'.mp hx)⟩,rfl⟩
  have : IsAlgClosed A := (IsAlgClosed.algebraicClosure_eq_bot_iff A K).mp ha
  apply top_unique
  intro x _
  rcases em (IsAlgebraic A x) with hi|hi
  · exact halg x hi.isIntegral
  exact h.of_closed hi

/-- Finite Euler approximation in algebraically closed valued fields of
residue characteristic zero with a coefficient field. Only the coefficient
and residue clauses of the scale enter this construction. -/
theorem approximate_euler [IsAlgClosed K] (H : Scale C v) (χ : Weight v) : Approx C χ := by
  obtain ⟨A,hA⟩ := exists_saturated H χ
  have hf := hA.base
  rw [hA.eq_top H] at hf
  exact fun S => hf S (by simp)

end TarskiAx

#print axioms TarskiAx.approximate_euler
