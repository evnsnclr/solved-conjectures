import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A local derivative estimate at the roots of a polynomial

A derivation D preserving a valuation ring and its filtration controls
the distance of w to every root of any polynomial over the constants of D.
The absolute values are multiplicative, so positive order means value < 1.
The root may lie in any valued extension. Only D on the original field
is needed.
-/
open Polynomial
noncomputable section
namespace MO21003.TaylorOrder

variable {A K L Γ : Type*} [CommRing A] [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ]

/-- If all the positive Taylor terms are dominated by the constant term
on a closed ball, a zero cannot lie in its open interior. -/
theorem root_bound (v : Valuation L Γ) (p : L[X]) {w r : L} {R : Γ}
    (hw : p.eval w ≠ 0) (hr : p.eval r = 0)
    (ht : ∀ n : ℕ, v ((hasseDeriv n p).eval w) * R ^ n ≤ v (p.eval w)) :
    R ≤ v (w-r) := by
  by_contra! h
  rw [v.map_sub_swap] at h
  let t := taylor w p
  have hz : v (p.eval w) ≠ 0 := by simpa using hw
  have hh : v (t.eval (r-w)) = v (p.eval w) := by
    rw [eval_eq_sum_range]
    have h₀ : t.coeff 0 * (r-w)^0 = p.eval w := by simp [t]
    refine (v.map_sum_eq_of_lt (j := 0) (by simp) ?_).trans (congrArg v h₀)
    intro i hi
    have hi₀ : i ≠ 0 := by simpa using (Finset.mem_sdiff.mp hi).2
    rw [h₀, map_mul, map_pow]
    by_cases hc : v (t.coeff i) = 0
    · rw [hc, zero_mul]
      exact pos_of_ne_zero hz
    refine (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h zero_le hi₀)
      (pos_of_ne_zero hc)).trans_le ?_
    rw [show t = taylor w p from rfl, taylor_coeff]
    exact ht i
  rw [show t = taylor w p from rfl, taylor_eval_sub, hr, map_zero] at hh
  exact hz hh.symm

variable [Algebra A K]

/-- The Hasse derivative estimate follows by differentiating successively.
The hypothesis on natural numbers holds at every valuation trivial on ℚ. -/
theorem hasse_bound (v : Valuation K Γ)
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (D : Derivation A K K)
    (hD : ∀ x, v (D x) ≤ v x) (p : A[X]) (w : K) (n : ℕ) :
    v (aeval w (hasseDeriv n p)) * v (D w) ^ n ≤ v (aeval w p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : derivative (hasseDeriv n p) = (n+1 : ℕ) • hasseDeriv (n+1) p := by
      have hh := DFunLike.congr_fun (hasseDeriv_comp (R := A) 1 n) p
      simpa only [LinearMap.comp_apply, hasseDeriv_one, Nat.choose_one_right,
        LinearMap.smul_apply, Nat.add_comm 1 n] using hh
    have hh := hD (aeval w (hasseDeriv n p))
    rw [D.map_aeval, smul_eq_mul, he, map_nsmul, nsmul_eq_mul, map_mul, map_mul,
      hnat _ (Nat.succ_ne_zero n), one_mul] at hh
    rw [pow_succ', ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hh zero_le).trans ih

variable [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- The resulting bound holds for roots in an arbitrary valued extension. -/
theorem root_distance (v : Valuation L Γ)
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1) (D : Derivation A K K)
    (hD : ∀ x, v (algebraMap K L (D x)) ≤ v (algebraMap K L x))
    (p : A[X]) {w : K} {r : L} (hw : aeval w p ≠ 0) (hr : aeval r p = 0) :
    v (algebraMap K L (D w)) ≤ v (algebraMap K L w - r) := by
  have he (q : A[X]) :
      (q.map (algebraMap A L)).eval (algebraMap K L w) = algebraMap K L (aeval w q) := by
    rw [eval_map_algebraMap]
    exact aeval_algHom_apply (IsScalarTower.toAlgHom A K L) w q
  apply root_bound v (p.map (algebraMap A L))
  · rw [he]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hw
  · rw [eval_map_algebraMap, hr]
  · intro n
    rw [hasseDeriv_map, he, he]
    exact hasse_bound (v.comap (algebraMap K L))
      (fun m hm => by rw [Valuation.comap_apply, map_natCast]; exact hnat m hm) D hD p w n

variable {ι : Type*} {I : Finset ι} {r : ι → L}

/-- The simple-pole expansion for a monic polynomial with distinct roots. -/
theorem partial_fraction {p q : L[X]} (hp : p = Lagrange.nodal I r)
    (hr : Set.InjOn r I) (hq : q.degree < p.degree) {w : L} (hw : p.eval w ≠ 0) :
    q.eval w / p.eval w =
      ∑ i ∈ I, (q.eval (r i) / p.derivative.eval (r i)) / (w - r i) := by
  classical
  subst p
  rw [Lagrange.degree_nodal] at hq
  have hw' (i) (hi : i ∈ I) : w ≠ r i := by
    rintro rfl
    exact hw (Lagrange.eval_nodal_at_node hi)
  have he := Lagrange.eval_interpolate_not_at_node (fun i => q.eval (r i)) hw'
  rw [← Lagrange.eq_interpolate hr hq] at he
  rw [he, mul_div_cancel_left₀ _ hw]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi, div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

/-- The local pole test for the entire partial fraction expansion. -/
theorem fraction_bound (v : Valuation L Γ)
    {p q : L[X]} (hp : p = Lagrange.nodal I r) (hr : Set.InjOn r I)
    (hq : q.degree < p.degree) {w d s : L} (hw : p.eval w ≠ 0)
    (hd : ∀ i ∈ I, v d ≤ v (w - r i))
    (hb : ∀ i ∈ I, v (s * (q.eval (r i) / p.derivative.eval (r i))) < 1) :
    v ((s * d) * (q.eval w / p.eval w)) < 1 := by
  rw [partial_fraction hp hr hq hw, Finset.mul_sum]
  apply v.map_sum_lt one_ne_zero
  intro i hi
  have hn : w - r i ≠ 0 := sub_ne_zero.mpr (by
    intro he
    exact hw (by rw [hp, he, Lagrange.eval_nodal_at_node hi]))
  have hd' : v (d / (w-r i)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (pos_of_ne_zero (by simpa using hn))]
    exact hd i hi
  rw [show s*d*((q.eval (r i)/p.derivative.eval (r i))/(w-r i)) =
      s*(q.eval (r i)/p.derivative.eval (r i))*(d/(w-r i)) by
        simp only [div_eq_mul_inv]; ac_rfl, map_mul]
  exact (mul_le_mul_of_nonneg_left hd' zero_le).trans_lt (by rw [mul_one]; exact hb i hi)

/-- Over the original field the estimate acquires one factor of the
uniformizer. The derivative is normalized by s D(w) = π J(s,w). -/
theorem jacobian_lt (v : Valuation L Γ)
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1) (D : Derivation A K K)
    (hD : ∀ x, v (algebraMap K L (D x)) ≤ v (algebraMap K L x))
    {p q : A[X]} (hp : p.map (algebraMap A L) = Lagrange.nodal I r)
    (hr : Set.InjOn r I)
    (hq : (q.map (algebraMap A L)).degree < (p.map (algebraMap A L)).degree)
    {w s π J : K} (hw : aeval w p ≠ 0) (hJ : s * D w = π * J)
    (hb : ∀ i ∈ I, v (algebraMap K L s * (aeval (r i) q / aeval (r i) p.derivative)) < 1) :
    v (algebraMap K L (π * (J * (aeval w q / aeval w p)))) < 1 := by
  have he (q : A[X]) :
      (q.map (algebraMap A L)).eval (algebraMap K L w) = algebraMap K L (aeval w q) := by
    rw [eval_map_algebraMap]
    exact aeval_algHom_apply (IsScalarTower.toAlgHom A K L) w q
  rw [← mul_assoc, ← hJ, map_mul (algebraMap K L), map_mul (algebraMap K L),
    map_div₀ (algebraMap K L), ← he, ← he]
  apply fraction_bound v hp hr hq
  · rw [he]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hw
  · intro i hi
    apply root_distance v hnat D hD p hw
    rw [← eval_map_algebraMap, hp, Lagrange.eval_nodal_at_node hi]
  · intro i hi
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap]
    exact hb i hi

/-- The multiplicative value of every nonzero element is a power of
the value of a uniformizer, with the unit factor retained. -/
def Uniformizer (v : Valuation K Γ) (π : K) : Prop :=
  π ≠ 0 ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ (n : ℤ) (u : K), v u = 1 ∧ x = u * π ^ n

theorem Uniformizer.of_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O K] [IsFractionRing O K]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 ↔ x ∈ Set.range (algebraMap O K))
    {π : O} (hπ : Irreducible π) :
    Uniformizer v (algebraMap O K π) := by
  have hmem (x : O) : v (algebraMap O K x) ≤ 1 := (hv _).mpr ⟨x,rfl⟩
  have hne : algebraMap O K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ.ne_zero
  refine ⟨hne, lt_of_le_of_ne (hmem _) ?_, ?_⟩
  · intro he
    obtain ⟨y,hy⟩ := (hv (algebraMap O K π)⁻¹).mp (by rw [map_inv₀, he, inv_one])
    apply hπ.not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨y,?_⟩
    apply IsFractionRing.injective O K
    rw [map_mul, hy, mul_inv_cancel₀ hne, map_one]
  · intro x hx
    obtain ⟨n,u,rfl⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
    refine ⟨n,algebraMap O K u,le_antisymm (hmem _) ?_, ?_⟩
    · have he : v (algebraMap O K u) * v (algebraMap O K (↑u⁻¹ : O)) = 1 := by
        rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      exact he.symm.le.trans (mul_le_of_le_one_right zero_le (hmem _))
    · rw [Units.smul_def, Algebra.smul_def]

theorem Uniformizer.cancel {v : Valuation K Γ} {π : K} (h : Uniformizer v π)
    {x : K} (hx : v (π * x) < 1) : v x ≤ 1 := by
  by_cases hz : x = 0
  · simp [hz]
  have hp : 0 < v π := pos_of_ne_zero (by simpa using h.1)
  obtain ⟨n,u,hu,rfl⟩ := h.2.2 x hz
  rw [map_mul, map_mul, hu, one_mul, map_zpow₀, mul_comm, ← zpow_add_one₀ hp.ne']
    at hx
  rw [map_mul, hu, one_mul, map_zpow₀, zpow_le_one_iff_right_of_lt_one₀ hp h.2.1]
  have hn := (zpow_lt_one_iff_right_of_lt_one₀ hp h.2.1).mp hx
  omega

/-- A derivation with the filtration bound on units and a uniformizer
has the same bound on the whole field. -/
theorem bounded_of_uniformizer (v : Valuation K Γ) {π : K} (hπ : Uniformizer v π)
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (D : Derivation A K K)
    (hp : v (D π) ≤ v π) (hu : ∀ u, v u = 1 → v (D u) ≤ 1) :
    ∀ x, v (D x) ≤ v x := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n,u,he,rfl⟩ := hπ.2.2 x hx
  have hn : v (n : K) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    have hc := hnat n.natAbs (Int.natAbs_ne_zero.mpr hn)
    rcases Int.natAbs_eq n with e | e
    · rw [e, Int.cast_natCast]
      exact hc.le
    · rw [e, Int.cast_neg, Int.cast_natCast, v.map_neg]
      exact hc.le
  have hpow : v (D (π^n)) ≤ v (π^n) := by
    rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, map_mul, map_mul]
    calc
      _ ≤ 1 * (v (π ^ (n-1)) * v π) :=
        mul_le_mul hn (mul_le_mul_of_nonneg_left hp zero_le) zero_le zero_le
      _ = _ := by rw [one_mul, ← map_mul, ← zpow_add_one₀ hπ.1, sub_add_cancel]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_mul, he, one_mul]
  apply (v.map_add _ _).trans
  rw [map_mul, map_mul, he, one_mul]
  exact max_le hpow (mul_le_of_le_one_right zero_le (hu u he))

/-- Normalize the derivative in the second argument of a biderivation.
The local integral-pair test and alternation suffice. -/
theorem normalized_bound (v : Valuation K Γ) {π : K} (hπ : Uniformizer v π)
    (hnat : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    (J : K → Derivation A K K) (hswap : ∀ x y, J x y = -J y x)
    (hself : ∀ x, J x x = 0)
    (hloc : ∀ x y, v x ≤ 1 → v y ≤ 1 → v (J x y) ≤ 1)
    (s : K) (hs : s ≠ 0) :
    ∀ x, v (((π/s) • J s) x) ≤ v x := by
  have h₀ : ∀ x, v (J π x) ≤ v x := by
    apply bounded_of_uniformizer v hπ hnat (J π)
    · rw [hself, map_zero]
      exact zero_le
    · exact fun u hu => hloc π u hπ.2.1.le hu.le
  have h₁ (u : K) (hu : v u = 1) : ∀ x, v ((π • J u) x) ≤ v x := by
    apply bounded_of_uniformizer v hπ hnat
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul]
      exact mul_le_of_le_one_right zero_le (hloc u π hu.le hπ.2.1.le)
    · intro z hz
      rw [Derivation.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_right zero_le (hloc u z hu.le hz.le)).trans hπ.2.1.le
  have hpos : 0 < v s := pos_of_ne_zero (by simpa using hs)
  apply bounded_of_uniformizer v hπ hnat
  · rw [Derivation.smul_apply, smul_eq_mul, hswap, map_mul, map_div₀, v.map_neg,
      div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (h₀ s) zero_le
  · intro u hu
    rw [Derivation.smul_apply, smul_eq_mul, hswap, map_mul, map_div₀, v.map_neg,
      div_mul_eq_mul_div, div_le_one₀ hpos]
    have hm := h₁ u hu s
    rwa [Derivation.smul_apply, smul_eq_mul, map_mul] at hm

variable {k Λ : Type*} [CommRing k] [Algebra k K] [LinearOrderedCommGroupWithZero Λ]

/-- Enlarge the ring of constants of a derivation. -/
def over (A : Type*) [CommRing A] [Algebra A K] (D : Derivation k K K)
    (h : ∀ a, D (algebraMap A K a) = 0) : Derivation A K K :=
  Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro a x
        change D (a • x) = a • D x
        rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, h, smul_zero, add_zero,
          smul_eq_mul] }
    (fun x y => D.leibniz x y)

/-- A biderivation integral on pairs from a DVR satisfies the adjoint
estimate at infinity. The valuation on the splitting field may have an
arbitrary value group as long as it extends the original comparison. -/
theorem jacobian_le (V : Valuation K Γ) (v : Valuation L Λ)
    (hv : ∀ x y, v (algebraMap K L x) ≤ v (algebraMap K L y) ↔ V x ≤ V y)
    (hnat : ∀ n : ℕ, n ≠ 0 → V (n : K) = 1)
    {π : K} (hπ : Uniformizer V π)
    (J : K → Derivation k K K) (hswap : ∀ x y, J x y = -J y x)
    (hself : ∀ x, J x x = 0)
    (hloc : ∀ x y, V x ≤ 1 → V y ≤ 1 → V (J x y) ≤ 1)
    {p q : A[X]} (hp : p.map (algebraMap A L) = Lagrange.nodal I r)
    (hr : Set.InjOn r I)
    (hq : (q.map (algebraMap A L)).degree < (p.map (algebraMap A L)).degree)
    {w s : K} (hw : aeval w p ≠ 0) (hs : s ≠ 0)
    (hA : ∀ a, J s (algebraMap A K a) = 0)
    (hb : ∀ i ∈ I, v (algebraMap K L s * (aeval (r i) q / aeval (r i) p.derivative)) < 1) :
    V (J s w * (aeval w q / aeval w p)) ≤ 1 := by
  let D := over A ((π/s) • J s) (fun a => by
    rw [Derivation.smul_apply, hA, smul_zero])
  have hD (z : K) : v (algebraMap K L (D z)) ≤ v (algebraMap K L z) :=
    (hv _ _).mpr (normalized_bound V hπ hnat J hswap hself hloc s hs z)
  have hnat' (n : ℕ) (hn : n ≠ 0) : v (n : L) = 1 := by
    have h₁ := hv n 1
    have h₂ := hv 1 n
    rw [map_natCast, map_one, map_one, hnat n hn, V.map_one] at h₁ h₂
    exact le_antisymm (h₁.mpr le_rfl) (h₂.mpr le_rfl)
  have hJ : s * D w = π * J s w := by
    change s * ((π / s) * J s w) = _
    rw [← mul_assoc, mul_div_cancel₀ _ hs]
  have he := jacobian_lt v hnat' D hD hp hr hq hw hJ hb
  apply hπ.cancel
  rw [lt_iff_not_ge]
  intro h
  have h' := (hv 1 (π * (J s w * (aeval w q / aeval w p)))).mpr (by rw [V.map_one]; exact h)
  rw [map_one, v.map_one] at h'
  exact he.not_ge h'

end MO21003.TaylorOrder

#print axioms MO21003.TaylorOrder.root_bound
#print axioms MO21003.TaylorOrder.hasse_bound
#print axioms MO21003.TaylorOrder.root_distance
#print axioms MO21003.TaylorOrder.partial_fraction
#print axioms MO21003.TaylorOrder.fraction_bound
#print axioms MO21003.TaylorOrder.jacobian_lt
#print axioms MO21003.TaylorOrder.Uniformizer.cancel
#print axioms MO21003.TaylorOrder.normalized_bound
#print axioms MO21003.TaylorOrder.Uniformizer.of_dvr
#print axioms MO21003.TaylorOrder.jacobian_le
