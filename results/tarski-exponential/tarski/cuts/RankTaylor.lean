import Implicit
import GeneralWitnessDC
import RankBound

/-!
Taylor inequalities of arbitrary order over the DC field. For the tail
starting at degree n+1, the derivative is the tail starting at degree n.
One application of the definable mean value theorem at each step suffices
for the uniform bound on the unit interval. The argument uses finite sums.
-/

noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology TarskiDC.Reg

variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]

def tail (e : N → N) (n : ℕ) (x : N) : N :=
  e x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : N)

omit [LinearOrder N] [IsOrderedRing N] in
theorem tail_step (e : N → N) (n : ℕ) (x : N) :
    tail e (n+1) x = tail e n x - x^n / (n.factorial : N) := by
  rw [tail, tail, Finset.sum_range_succ, sub_add_eq_sub_sub]

omit [IsOrderedRing N] in
theorem tail_zero {e : N → N} (he : ExpLaws e) (n : ℕ) : tail e (n+1) 0 = 0 := by
  induction n with
  | zero => simp [tail, he.zero]
  | succ n ih => rw [tail_step, ih]; simp

section Derivatives
variable [TopologicalSpace N] [OrderTopology N]

private theorem power_slope (x : N) (n : ℕ) :
    ∃ h : N → N, ContinuousAt h x ∧ h x = ((n+1 : ℕ) : N) * x ^ n ∧
      ∀ y : N, y ^ (n+1) - x ^ (n+1) = h y * (y-x) := by
  induction n with
  | zero => exact ⟨fun _ => 1, continuousAt_const, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨h, hc, hx, hs⟩ := ih
    refine ⟨fun y => x ^ (n+1) + y * h y, continuousAt_const.add
      (continuousAt_id.mul hc), ?_, ?_⟩
    · dsimp only
      simp only [hx, Nat.cast_succ, pow_succ]
      ring
    · intro y
      rw [pow_succ y (n+1), pow_succ x (n+1), add_mul, mul_assoc y, ← hs]
      ring

private theorem tail_slope {e : N → N} (he : ExpLaws e) (x : N) (n : ℕ) :
    ∃ h : N → N, ContinuousAt h x ∧ h x = tail e n x ∧
      ∀ y : N, tail e (n+1) y - tail e (n+1) x = h y * (y-x) := by
  induction n with
  | zero =>
    refine ⟨fun y => Reg.slope e (y,x), ?_, ?_, ?_⟩
    · exact (slope_cont he).continuousAt.comp (f := fun y : N => (y, x))
        (continuousAt_id.prodMk continuousAt_const)
    · simp [Reg.slope, tail]
    · intro y
      rw [slope_diff]
      simp [tail]
  | succ n ih =>
    obtain ⟨a, ha, hax, has⟩ := ih
    obtain ⟨b, hb, hbx, hbs⟩ := power_slope x n
    refine ⟨fun y => a y - b y / ((n+1).factorial : N), ha.sub (hb.div_const _), ?_, ?_⟩
    · dsimp only
      rw [hax, hbx, tail_step, Nat.factorial_succ, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity : ((n+1 : ℕ) : N) ≠ 0)]
    · intro y
      rw [tail_step e (n+1) y, tail_step e (n+1) x, sub_sub_sub_comm,
        has, ← sub_div, hbs]
      ring

theorem tail_deriv {e : N → N} (he : ExpLaws e) (x : N) (n : ℕ) :
    Deriv (tail e (n+1)) x (tail e n x) := by
  obtain ⟨a, ha, hx, hs⟩ := tail_slope he x n
  rw [← hx]
  exact deriv_of_secant ha (Filter.Eventually.of_forall hs)

end Derivatives

variable [L.Structure N]

theorem tail_def (ha : Agrees N) (n : ℕ) : Unary (tail (E : N → N) n) := by
  have hp (k : ℕ) : Defs.Td (fun v : Fin 1 → N => (v 0)^k) := by
    induction k with
    | zero => simpa only [pow_zero] using (Defs.const (α := Fin 1) (1 : N))
    | succ k ih => simp_rw [pow_succ]; exact Defs.mul ha ih (Defs.var 0)
  have h : Defs.Td (fun v : Fin 1 → N => tail E n (v 0)) := by
    unfold tail
    apply Defs.sub ha (Defs.exp (Defs.var 0))
    refine Defs.sum ha (u := fun (v : Fin 1 → N) k => (v 0)^k / (k.factorial : N))
      (Finset.range n) ?_
    intro i
    simp only [div_eq_mul_inv]
    exact Defs.mul ha (hp i) (Defs.const _)
  exact Set.TermDefinable.definable_tupleGraph _ _ h

theorem taylor_bound (ha : Agrees N) (dc : DC N) (he : ExpLaws (E : N → N))
    (n : ℕ) (x : N) (hx : |x| ≤ 1) :
    |E x - ∑ k ∈ Finset.range (n+1), x ^ k / (k.factorial : N)| ≤ 4 * |x| ^ (n+1) := by
  let : TopologicalSpace N := Preorder.topology N
  let : OrderTopology N := ⟨rfl⟩
  have h (m : ℕ) : ∀ y : N, |y| ≤ 1 → |tail E m y| ≤ 4 * |y| ^ m := by
    induction m with
    | zero =>
      intro y hy
      simp only [tail, Finset.range_zero, Finset.sum_empty, sub_zero,
        abs_of_pos (he.pos y), pow_zero, mul_one]
      exact (he.inc.monotone ((le_abs_self _).trans hy)).trans he.at_one
    | succ m ih =>
      intro y hy
      by_cases hy' : y = 0
      · subst y
        rw [tail_zero he, abs_zero]
        positivity
      obtain ⟨z, hz, hz'⟩ := mean_zero (ScalarRules.ofDC ha dc)
        (g := tail E (m+1)) (dg := tail E m) (tail_def ha (m+1)) (tail_zero he m)
        (abs_pos.mpr hy') (fun t _ => tail_deriv he t m) y
          ⟨neg_abs_le _, le_abs_self _⟩
      have hzy : |z| ≤ |y| := abs_le.mpr hz
      rw [hz', abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((ih z (hzy.trans hy)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzy m) (by norm_num)))
        (abs_nonneg _)
  exact h (n+1) x hx

end TarskiDC.Rank

#print axioms TarskiDC.Rank.tail_deriv
#print axioms TarskiDC.Rank.taylor_bound
