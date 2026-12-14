import TraceAdjoint
import MomentInjective
import TraceBound
import Transfer
import Mathlib.NumberTheory.RatFunc.Ostrowski

/-!
# From the trace lattice to strict adjoints in the affine chart

Use Li's infinity valuation, the trace pairing and the divided difference
formula in the original affine coordinates. The absolute value of the
chart variable exceeds one. The coefficient field has trivial valuation.
-/

open scoped Polynomial RatFunc
open FunctionField FunctionField.Chart Polynomial

noncomputable section
namespace MO21003.InfinityLattice

variable (k : Type*) [Field k] {K L Γ : Type*} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] [Algebra k⟮X⟯ L]

local notation "O" => inftyValuationSubring k
local notation "x₀" => (RatFunc.X : k⟮X⟯)
local notation "ι" => algebraMap k⟮X⟯ L

/-- Mathlib's classification on the rational function field identifies
the restriction at every valued extension with the infinity valuation. -/
theorem restriction_at_infinity (v : Valuation L Γ)
    (hc : ∀ c : k, c ≠ 0 → v (ι (RatFunc.C c)) = 1)
    (hx : 1 < v (ι x₀)) (r : k⟮X⟯) :
    v (ι r) ≤ 1 ↔ r ∈ O := by
  classical
  let w := v.comap ι
  have : w.IsTrivialOn k := ⟨hc⟩
  have he := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X
    (v := w) hx r 1
  rw [w.map_one, map_one] at he
  rw [Valuation.mem_valuationSubring_iff]
  exact he

theorem t_small : (O).valuation (tRatFunc k) < 1 := by
  apply ((O).valuation_lt_one_iff (tA k)).mp
  rw [maximalIdeal_infty_eq_span_t]
  exact Ideal.subset_span (Set.mem_singleton _)

variable [Algebra k⟮X⟯ K]

/-- The extra order of vanishing in AtInfinity puts the trace of x h
against every integral argument in the maximal ideal. -/
theorem trace_small {h : K} (hh : AtInfinity k K h) (z : K) (hz : IsIntegral O z) :
    (O).valuation (Algebra.trace k⟮X⟯ K (XK k K * h * z)) < 1 := by
  have he : Algebra.trace k⟮X⟯ K (XK k K * h * z) =
      tRatFunc k * (Algebra.trace k⟮X⟯ K (h*z) / tRatFunc k ^ 2) := by
    rw [mul_assoc, XK, ← Algebra.smul_def, map_smul, smul_eq_mul, tRatFunc, one_div]
    have hx : x₀ ≠ 0 := RatFunc.X_ne_zero
    field_simp
  rw [he, map_mul]
  exact (mul_le_of_le_one_right zero_le
    (((O).valuation_le_one_iff _).mpr (hh z hz))).trans_lt (t_small k)

variable [CharZero k] [FiniteDimensional k⟮X⟯ K] [IsAlgClosed L]

theorem conjugates_small (v : Valuation L Γ)
    (hc : ∀ c : k, c ≠ 0 → v (ι (RatFunc.C c)) = 1)
    (hx : 1 < v (ι x₀)) {h : K} (hh : AtInfinity k K h)
    (σ : K →ₐ[k⟮X⟯] L) : v (ι x₀ * σ h) < 1 := by
  have hn (n : ℕ) (hn : n ≠ 0) : v (n : L) = 1 := by
    simpa only [map_natCast] using hc (n : k) (Nat.cast_ne_zero.mpr hn)
  have he := small_conjugates_of_trace v O (restriction_at_infinity k v hc hx)
    hn _ (trace_small k hh) σ
  rw [map_mul, XK, AlgHom.commutes] at he
  exact he

variable [Algebra.IsSeparable k⟮X⟯ K]

/-- Each representative supplied by the moment construction gives a strict
adjoint at every extension with trivial constants and |x| > 1. -/
theorem strict_of_trace (v : Valuation L Γ)
    (hc : ∀ c : k, c ≠ 0 → v (ι (RatFunc.C c)) = 1)
    (hx : 1 < v (ι x₀)) {h : K} (hh : AtInfinity k K h)
    {q : k⟮X⟯[X]} {y : K} (hy : aeval y q = 0)
    (hgen : IntermediateField.adjoin k⟮X⟯ {y} = ⊤)
    (hsep : (q.map ι).Separable) :
    StrictAdjoint v (ι x₀)
      ((traceAdjoint q (fun i => Algebra.trace k⟮X⟯ K (h*y^i))).map ι) (q.map ι) := by
  intro r hr
  rw [eval_map_algebraMap] at hr
  rw [eval_map_algebraMap, derivative_map, eval_map_algebraMap]
  have hn := ((separable_map _).mp hsep).aeval_derivative_ne_zero hr
  have hp : 0 < v (aeval r q.derivative) := pos_of_ne_zero (by simpa using hn)
  rcases TraceAdjoint.at_root h hy hgen hr with he | ⟨σ,_,he⟩
  · rw [he, mul_zero, map_zero]
    exact hp
  · rw [he, ← mul_assoc, map_mul]
    exact mul_lt_of_lt_one_left hp (conjugates_small k v hc hx hh σ)

end MO21003.InfinityLattice

#print axioms MO21003.InfinityLattice.restriction_at_infinity
#print axioms MO21003.InfinityLattice.conjugates_small
#print axioms MO21003.InfinityLattice.strict_of_trace
