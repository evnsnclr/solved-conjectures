import Descent
import OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Sampling
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-!
# From algebraic coordinate relations to a rational lift

The Hilbert sampler is due to OpenAI, openai/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. We allow nonmonic relations
over ℚ[T] by normalizing each one before lifting. The same sampler is
used for both coordinates. Agreement on this sampler suffices for an
identity of rational functions.
-/

open Filter Polynomial OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert

namespace MO21003
noncomputable section

namespace Sampler

def parameter (s : Sample ℚ[X]) (i : s.I) : ℚ := s.ev i X

theorem ev_parameter (s : Sample ℚ[X]) (i : s.I) :
    s.ev i = evalRingHom (parameter s i) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  simp [parameter]

/-- A sampler avoids every finite set of exceptional parameters. -/
theorem avoids_finite (s : Sample ℚ[X]) :
    Tendsto (parameter s) s.filter cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro a
  change ∀ᶠ i in s.filter, parameter s i ≠ a
  filter_upwards [s.dense (X_sub_C_ne_zero a)] with i hi
  rw [ev_parameter] at hi
  simpa only [coe_evalRingHom, eval_sub, eval_X, eval_C, sub_ne_zero] using hi

/-- Multiplying the old root by the specialized leading coefficient
produces a root of the integral normalization. -/
theorem lift_sampled_coordinate (s : Sample ℚ[X]) (x : s.I → ℚ) (P : Polynomial ℚ[X])
    (hp : P ≠ 0)
    (hx : ∀ᶠ i in s.filter, P.eval₂ (s.ev i) (x i) = 0) :
    ∃ u : RatFunc ℚ, ∀ᶠ i in s.filter, ev (parameter s i) u = x i := by
  have hd : 1 ≤ P.natDegree := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    have h0 : P.coeff 0 = 0 := by
      apply s.inj
      filter_upwards [hx] with i hi
      rw [eq_C_of_natDegree_eq_zero h, eval₂_C] at hi
      exact hi
    exact hp ((eq_C_of_natDegree_eq_zero h).trans (by rw [h0, map_zero]))
  let L := P.leadingCoeff
  have hL : L ≠ 0 := leadingCoeff_ne_zero.mpr hp
  let z (i : s.I) := s.ev i L * x i
  have hz : ∀ᶠ i in s.filter, (P.integralNormalization.map (s.ev i)).eval (z i) = 0 := by
    filter_upwards [hx] with i hi
    dsimp only [z, L]
    rw [eval_map, integralNormalization_eval₂_leadingCoeff_mul hd, hi, mul_zero]
  obtain ⟨A, hA⟩ := s.lift P.integralNormalization (monic_integralNormalization hp) z hz
  refine ⟨fraction A L, ?_⟩
  filter_upwards [hA, (avoids_finite s).eventually (eval_fraction A L hL),
    (avoids_finite s).eventually (eventually_eval_ne_zero_cofinite hL)] with i hi he hn
  rw [he, div_eq_iff hn, mul_comm]
  dsimp only [z] at hi
  rw [ev_parameter] at hi
  exact hi.symm

theorem eq_on_sample (s : Sample ℚ[X]) {u v : RatFunc ℚ}
    (h : ∀ᶠ i in s.filter, ev (parameter s i) u = ev (parameter s i) v) : u = v := by
  have e : u.num * v.denom = v.num * u.denom := by
    apply sub_eq_zero.mp
    apply s.inj
    filter_upwards [h, (avoids_finite s).eventually (regular u),
      (avoids_finite s).eventually (regular v)] with i hi hu hv
    rw [ev_parameter, map_sub, sub_eq_zero, coe_evalRingHom, eval_mul, eval_mul]
    exact (div_eq_div_iff hu hv).mp hi
  exact ((RatFunc.num_mul_eq_mul_denom_iff (RatFunc.denom_ne_zero v)).mp e).trans
    (RatFunc.num_div_denom v)

theorem lift_coordinate (s : Sample ℚ[X]) (x : ℚ → ℚ) (P : Polynomial ℚ[X])
    (hp : P ≠ 0)
    (hx : ∀ᶠ t in (cofinite : Filter ℚ), P.eval₂ (evalRingHom t) (x t) = 0) :
    ∃ u : RatFunc ℚ, ∀ᶠ i in s.filter, ev (parameter s i) u = x (parameter s i) := by
  refine lift_sampled_coordinate s (fun i => x (parameter s i)) P hp ?_
  filter_upwards [(avoids_finite s).eventually hx] with i hi
  rw [ev_parameter]
  exact hi

end Sampler

open Sampler

/-- Rational points on a cover with both coordinates algebraically constrained
over its parameter give a rational lift of that cover. -/
theorem lift_on_cover (f : MvPolynomial (Fin 2) ℚ) (g : RatFunc ℚ)
    (x y : ℚ → ℚ) (P Q : Polynomial ℚ[X]) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : ∀ᶠ t in (cofinite : Filter ℚ), P.eval₂ (evalRingHom t) (x t) = 0)
    (hy : ∀ᶠ t in (cofinite : Filter ℚ), Q.eval₂ (evalRingHom t) (y t) = 0)
    (hxy : ∀ᶠ t in (cofinite : Filter ℚ),
      MvPolynomial.eval ![x t, y t] f = RatFunc.eval (RingHom.id ℚ) t g) :
    ∃ u v : RatFunc ℚ, MvPolynomial.aeval ![u, v] f = g := by
  let s := Univariate.sample
  obtain ⟨u, hu⟩ := lift_coordinate s x P hp hx
  obtain ⟨v, hv⟩ := lift_coordinate s y Q hq hy
  refine ⟨u, v, eq_on_sample s ?_⟩
  filter_upwards [hu, hv, (avoids_finite s).eventually hxy,
    (avoids_finite s).eventually (pair_eval f u v)] with i hi hj hpt hspec
  rw [hspec, hi, hj]
  exact hpt

end
end MO21003

#print axioms MO21003.lift_on_cover
