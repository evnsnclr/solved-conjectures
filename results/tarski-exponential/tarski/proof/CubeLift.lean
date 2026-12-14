import Cube
import StandardLift

/-!
# Existence of a fixed-system lift under the cube minimum scheme

Use a rational cube around the real root on which the root is isolated. In the
ordered field take the minimum supplied by CubeMinimum. Comparison with every
rational point forces the residue of that minimum to be a zero. Isolation puts
the minimum strictly inside the cube with regular Jacobian, hence at an actual
zero. No surjectivity of standard part and no saturation are needed.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial ArchimedeanClass
open scoped Topology
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

private theorem std_abs (x : K) : stdPart |x| = |stdPart x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (stdPart_nonneg h)]
  · rw [abs_of_nonpos h, stdPart_neg, abs_of_nonpos (stdPart_nonpos h)]

private theorem finite_abs {x : K} (h : 0 ≤ mk x) : 0 ≤ mk |x| := by
  rcases le_total 0 x with h'|h'
  · rwa [abs_of_nonneg h']
  · rwa [abs_of_nonpos h', mk_neg]

private theorem finite_graph (e : K → K) (g : Fin l → Fin n)
    (hefin : ∀ x, 0 ≤ mk x → 0 ≤ mk (e x)) (y : Fin n → K)
    (hy : ∀ i, 0 ≤ mk (y i)) : ∀ i, 0 ≤ mk (graph e g y i) := by
  rintro (j|i)
  · exact hy j
  · exact hefin _ (hy (g i))

private theorem std_graph (e : K → K) (g : Fin l → Fin n)
    (hest : ∀ x, 0 ≤ mk x → stdPart (e x) = Real.exp (stdPart x)) (y : Fin n → K)
    (hy : ∀ i, 0 ≤ mk (y i)) :
    stdPart ∘ graph e g y = graph Real.exp g (stdPart ∘ y) := by
  funext i
  cases i with
  | inl j => rfl
  | inr i => exact hest _ (hy (g i))

private theorem finite_system (e : K → K) (g : Fin l → Fin n) (P : Equations n l)
    (hefin : ∀ x, 0 ≤ mk x → 0 ≤ mk (e x)) (y : Fin n → K)
    (hy : ∀ i, 0 ≤ mk (y i)) (k : Fin n) : 0 ≤ mk (system e g P y k) := by
  have h : Algebra.adjoin ℚ (Set.range (graph e g y)) ≤ boundedAlgebra K := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact finite_graph e g hefin y hy i
  apply h
  rw [← aeval_range]
  exact ⟨P k,rfl⟩

private theorem std_system (e : K → K) (g : Fin l → Fin n) (P : Equations n l)
    (hefin : ∀ x, 0 ≤ mk x → 0 ≤ mk (e x))
    (hest : ∀ x, 0 ≤ mk x → stdPart (e x) = Real.exp (stdPart x)) (y : Fin n → K)
    (hy : ∀ i, 0 ≤ mk (y i)) (k : Fin n) :
    stdPart (system e g P y k) = system Real.exp g P (stdPart ∘ y) k := by
  unfold system
  rw [stdPart_aeval _ (finite_graph e g hefin y hy), std_graph e g hest y hy]

private theorem rational_density (x : Fin n → ℝ) {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 x) :
    ∃ q : Fin n → ℚ, (fun i ↦ (q i : ℝ)) ∈ s := by
  have hd : DenseRange (fun q : Fin n → ℚ ↦ (fun i ↦ (q i : ℝ))) :=
    DenseRange.piMap (f := fun (_ : Fin n) ↦ (fun q : ℚ ↦ (q : ℝ))) (fun _ ↦ Rat.denseRange_cast)
  exact hd.mem_nhds hs

private theorem rational_isolation (g : Fin l → Fin n) (P : Equations n l)
    (x : Fin n → ℝ) (hreg : (expJac g P (graph Real.exp g x)).det ≠ 0) :
    ∃ (c : Fin n → ℚ) (r : ℚ), 0 < r ∧ (∀ i, |x i - c i| < (r : ℝ)) ∧
      ∀ y : Fin n → ℝ, (∀ i, |y i - c i| ≤ (r : ℝ)) →
      system Real.exp g P y = system Real.exp g P x → y = x := by
  obtain ⟨R,hR,his⟩ := regular_isolated g P x hreg
  obtain ⟨r,hr,hrR⟩ := exists_rat_btwn (half_pos hR)
  obtain ⟨c,hc⟩ := rational_density x (Metric.ball_mem_nhds x hr)
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr] at hc
  have hxc (i) : |x i - c i| < (r : ℝ) := by
    rw [abs_sub_comm]
    simpa [Real.norm_eq_abs] using hc i
  refine ⟨c,r,by exact_mod_cast hr,hxc,?_⟩
  intro y hy
  apply his
  intro i
  have H := abs_sub_le (y i) (c i : ℝ) (x i)
  rw [abs_sub_comm (c i : ℝ)] at H
  linarith [hy i, hxc i]

private theorem min_residue_zero (e : K → K) (g : Fin l → Fin n) (P : Equations n l)
    (hefin : ∀ x, 0 ≤ mk x → 0 ≤ mk (e x))
    (hest : ∀ x, 0 ≤ mk x → stdPart (e x) = Real.exp (stdPart x))
    (x : Fin n → ℝ) (hx : system Real.exp g P x = 0)
    (c : Fin n → ℚ) (r : ℚ) (hr : 0 < r) (hc : ∀ i, |x i - c i| < (r : ℝ))
    (y : Fin n → K) (hy : ∀ i, 0 ≤ mk (y i))
    (hm : ∀ v : Fin n → K, (∀ i, |v i - c i| ≤ (r : K)) →
      ∀ i, ∃ j, |system e g P y i| ≤ |system e g P v j|) :
    system Real.exp g P (stdPart ∘ y) = 0 := by
  funext i
  change system Real.exp g P (stdPart ∘ y) i = 0
  rw [← std_system e g P hefin hest y hy i]
  by_contra hne
  let u := |stdPart (system e g P y i)|
  have hu : 0 < u := abs_pos.mpr hne
  have hbox : x ∈ Metric.ball (fun j ↦ (c j : ℝ)) (r : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by exact_mod_cast hr : (0 : ℝ) < r)]
    simpa [Real.norm_eq_abs] using hc
  have hsmall : ∀ᶠ z in 𝓝 x, ‖system Real.exp g P z‖ < u :=
    ((continuous_system g P).norm.continuousAt (x := x)).eventually
      (gt_mem_nhds (by simpa [hx] using hu))
  obtain ⟨q,hq,hq'⟩ := rational_density x (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hbox) hsmall)
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by exact_mod_cast hr : (0 : ℝ) < r)] at hq
  let v := fun j ↦ (q j : K)
  have hv (j) : |v j - c j| ≤ (r : K) := by
    have h : |(q j : ℝ) - c j| < (r : ℝ) := by simpa [Real.norm_eq_abs] using hq j
    have ht : |q j - c j| ≤ r := by exact_mod_cast h.le
    unfold v
    exact_mod_cast ht
  obtain ⟨j,hj⟩ := hm v hv i
  have hfv : ∀ j, 0 ≤ mk (v j) := fun j ↦ mk_ratCast_nonneg _
  have hineq := stdPart_monotoneOn (finite_abs (finite_system e g P hefin y hy i))
    (finite_abs (finite_system e g P hefin v hfv j)) hj
  rw [std_abs, std_abs, std_system e g P hefin hest v hfv j,
    show stdPart ∘ v = fun j ↦ (q j : ℝ) from funext fun _ ↦ stdPart_ratCast _] at hineq
  change ‖system Real.exp g P (fun j ↦ (q j : ℝ))‖ < u at hq'
  have hj' := (pi_norm_lt_iff hu).mp hq' j
  rw [Real.norm_eq_abs] at hj'
  exact not_lt_of_ge hineq hj'

theorem exists_fixed_lift (e : K → K) (g : Fin l → Fin n) (P : Equations n l)
    (a : Coordinates n l → ℝ) (hefin : ∀ x, 0 ≤ mk x → 0 ≤ mk (e x))
    (hest : ∀ x, 0 ≤ mk x → stdPart (e x) = Real.exp (stdPart x))
    (hmin : CubeMinimum e g P) (ha : ∀ k, aeval a (P k) = 0)
    (hreg : (expJac g P a).det ≠ 0) (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) :
    ∃ z : Coordinates n l → K, (∀ i, z (.inr i) = e (z (.inl (g i)))) ∧
      stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧ ∀ k, aeval z (P k) = 0 := by
  let x := fun j ↦ a (.inl j)
  have hgraph : graph Real.exp g x = a := by
    funext i
    cases i with
    | inl j => rfl
    | inr i => exact (hexp i).symm
  have hx : system Real.exp g P x = 0 := by
    funext i
    unfold system
    rw [hgraph,ha]
    rfl
  obtain ⟨c,r,hr,hc,his⟩ := rational_isolation g P x (hgraph.symm ▸ hreg)
  have hrK : (0 : K) < r := by exact_mod_cast hr
  obtain ⟨y,hy,hm,hi⟩ := hmin (fun j ↦ (c j : K)) r hrK
  have hdy (i) : 0 ≤ mk (y i - c i) :=
    (mk_ratCast_nonneg r).trans (mk_le_mk_of_abs (by rw [abs_of_pos hrK]; exact hy i))
  have hfy (i) : 0 ≤ mk (y i) := by
    have h := (le_min (hdy i) (mk_ratCast_nonneg (c i))).trans (min_le_mk_add _ _)
    rwa [sub_add_cancel] at h
  have hsy (i) : stdPart |y i - c i| = |stdPart (y i) - c i| := by
    rw [std_abs, stdPart_sub (hfy i) (mk_ratCast_nonneg _), stdPart_ratCast]
  have hry : stdPart ∘ y = x := by
    apply his
    · intro i
      have h := stdPart_monotoneOn (finite_abs (hdy i)) (mk_ratCast_nonneg r) (hy i)
      rw [hsy, stdPart_ratCast] at h
      exact h
    · rw [hx]
      exact min_residue_zero e g P hefin hest x hx c r hr hc y hfy hm
  have hstrict (i) : |y i - c i| < (r : K) := by
    by_contra! h
    have h' := stdPart_monotoneOn (mk_ratCast_nonneg r) (finite_abs (hdy i)) h
    rw [stdPart_ratCast, hsy, show stdPart (y i) = x i from congrFun hry i] at h'
    exact not_lt_of_ge h' (hc i)
  let z := graph e g y
  have hst : stdPart ∘ z = a := by
    rw [show z = graph e g y from rfl, std_graph e g hest y hfy, hry, hgraph]
  have hf : ∀ i, 0 ≤ mk (z i) := finite_graph e g hefin y hfy
  have hz : (expJac g P z).det ≠ 0 := by
    let w : Coordinates n l → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
    intro h
    have hw : (expJac g P w).det = 0 :=
      Subtype.ext ((map_expJac_det (boundedAlgebra K).val g P w).trans h)
    apply hreg
    rw [← hst]
    exact (map_expJac_det (residue K) g P w).symm.trans
      ((congrArg (residue K) hw).trans (map_zero _))
  exact ⟨z,fun _ ↦ rfl,hst,hf,fun k ↦ congrFun (hi hstrict hz) k⟩

end TarskiLift
