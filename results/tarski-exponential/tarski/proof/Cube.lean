import RegularReal

/-!
# A first-order minimum principle on closed cubes

For fixed finite data g and P this assertion uses only ordered-field operations,
the exponential function and first-order quantifiers. Over the reals it follows
from compactness and the inverse function theorem. We use it as an explicit
additional hypothesis on nonstandard fields.
-/

noncomputable section
namespace TarskiLift
open Filter
open scoped Topology
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

def CubeMinimum (e : K → K) (g : Fin l → Fin n) (P : Equations n l) : Prop :=
  ∀ (x : Fin n → K) (r : K), 0 < r → ∃ y : Fin n → K,
    (∀ i, |y i - x i| ≤ r) ∧
    (∀ v : Fin n → K, (∀ i, |v i - x i| ≤ r) →
      ∀ i, ∃ j, |system e g P y i| ≤ |system e g P v j|) ∧
    ((∀ i, |y i - x i| < r) → (expJac g P (graph e g y)).det ≠ 0 → system e g P y = 0)

theorem zero_of_regular_min {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hmin : ∀ᶠ x in 𝓝 y, ‖f y‖ ≤ ‖f x‖)
    {e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (hd : HasStrictFDerivAt f (e : _ →L[ℝ] _) y) : f y = 0 := by
  by_contra hne
  have H : ∀ᶠ v in 𝓝 (f y), ‖f y‖ ≤ ‖v‖ := by
    rw [← hd.map_nhds_eq_of_equiv]
    exact hmin
  have hc : Tendsto (fun r : ℝ ↦ r • f y) (𝓝[<] 1) (𝓝 (f y)) := by
    have h : ContinuousWithinAt (fun r : ℝ ↦ r • f y) (Set.Iio 1) 1 :=
      ((continuous_id.smul (continuous_const (y := f y)) :
      Continuous (fun r : ℝ ↦ r • f y)).continuousAt (x := 1)).continuousWithinAt
        (s := Set.Iio 1)
    simpa only [one_smul] using h.tendsto
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 from
    Ioo_mem_nhdsLT zero_lt_one).and (hc.eventually H)).exists
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] at h
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hr.2)

theorem continuous_system (g : Fin l → Fin n) (P : Equations n l) :
    Continuous (system Real.exp g P) := by
    apply continuous_pi
    intro k
    unfold system
    generalize P k = p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [MvPolynomial.aeval_C]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      apply hp.mul
      cases i with
      | inl j => exact continuous_apply j
      | inr i => exact (continuous_apply (g i)).rexp

theorem real_cubeMinimum (g : Fin l → Fin n) (P : Equations n l) :
    CubeMinimum Real.exp g P := by
  intro x r hr
  let f := system Real.exp g P
  have hc := continuous_system g P
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x,Metric.mem_closedBall_self hr.le⟩ hc.norm.continuousOn
  refine ⟨y,?_,?_,?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le] at hy
    simpa [Real.norm_eq_abs] using hy
  · intro v hv i
    have hv' : v ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
      simpa [Real.norm_eq_abs] using hv
    change ∃ j, |f y i| ≤ |f v j|
    by_contra! h
    have hp : 0 < |f y i| := (abs_nonneg _).trans_lt (h i)
    have hx : ‖f v‖ < |f y i| :=
      (pi_norm_lt_iff hp).mpr (fun j ↦ by simpa [Real.norm_eq_abs] using h j)
    have hy' : |f y i| ≤ ‖f y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f y) i
    exact not_lt_of_ge (hy'.trans (hm hv')) hx
  · intro hi hreg
    obtain ⟨e,he⟩ := regular_deriv g P y hreg
    apply zero_of_regular_min _ he
    have hball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      simpa [Real.norm_eq_abs] using hi
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
    exact hm (Metric.ball_subset_closedBall hz)

end TarskiLift
