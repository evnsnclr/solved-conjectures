import Secant

/-!
A uniform inverse estimate on a cube, valid over non-Archimedean fields.
We use a fixed inverse at the centre and genuine field-valued radii.
-/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {n : ℕ} {e : K → K}

theorem interval_small {P : K → Prop} {x : K} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : K, 0 < r ∧ ∀ y : K, |y-x| ≤ r → P y := by
  obtain ⟨l,u,⟨hl,hu⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  refine ⟨min (x-l) (u-x) / 2, half_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)), ?_⟩
  intro y hy
  apply he
  have a := min_le_left (x-l) (u-x)
  have b := min_le_right (x-l) (u-x)
  rw [abs_le] at hy
  constructor <;> linarith

theorem cube_small {P : (Fin n → K) × (Fin n → K) → Prop} {x : Fin n → K}
    (h : ∀ᶠ z in 𝓝 (x,x), P z) :
    ∃ r : K, 0 < r ∧ ∀ z ∈ cube x r, ∀ w ∈ cube x r, P (z,w) := by
  by_contra! hn
  choose! z hz w hw hb using hn
  have tends (g : K → Fin n → K) (hg : ∀ t, 0 < t → g t ∈ cube x t) :
      Tendsto g (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : Tendsto (fun t : K => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have lo : Tendsto (fun t => x i - t) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).sub ht
    have hi : Tendsto (fun t => x i + t) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).add ht
    apply lo.squeeze' hi
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      linarith only [(abs_le.mp (hg t ht' i)).1]
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      linarith only [(abs_le.mp (hg t ht' i)).2]
  have he : ∀ᶠ t : K in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp⟩ := (he.and (((tends z hz).prodMk_nhds (tends w hw)).eventually h)).exists
  exact hb t ht hp

abbrev Square (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

omit [TopologicalSpace K] [OrderTopology K] in
theorem small_mulVec {H : Square K n} (hn : 0 < n)
    (hm : ∀ i j, |H i j| < 1 / (2 * (n : K))) {z : Fin n → K} {d : K}
    (_hd : 0 ≤ d) (hz : ∀ i, |z i| ≤ d) (i : Fin n) :
    |H.mulVec z i| ≤ d / 2 := by
  have hn' : (0 : K) < n := by exact_mod_cast hn
  change |∑ j, H i j * z j| ≤ d / 2
  calc
    _ ≤ ∑ j, |H i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (1 / (2 * (n : K))) * d := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hm i j).le (hz j) (abs_nonneg _) (by positivity)
    _ = d / 2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

def systemAt (f : M →+* K) (e : K → K) (P : Fin n → Poly M n) (x : Fin n → K) :=
  fun i => ev f e (P i) x

def Estimate (F : (Fin n → K) → Fin n → K) (B : Square K n) (x : Fin n → K) (r : K) : Prop :=
  ∀ z ∈ cube x r, ∀ w ∈ cube x r, ∀ d : K, 0 ≤ d →
    (∀ i, |z i - w i| ≤ d) → ∀ i, |(z-w - B.mulVec (F z - F w)) i| ≤ d / 2

theorem inverse_estimate (f : M →+* K) (he : ExpLaws e) (P : Fin n → Poly M n)
    (x : Fin n → K) (hn : 0 < n) (hr : (jac f e P x).det ≠ 0) :
    ∃ r : K, 0 < r ∧ Estimate (systemAt f e P) (jac f e P x)⁻¹ x r ∧
      ∀ z ∈ cube x r, (jac f e P z).det ≠ 0 := by
  obtain ⟨A,ha,hd,hs⟩ := secant_matrix f he P
  let B := (jac f e P x)⁻¹
  let H := fun p => (1 : Square K n) - B * A p
  have hc : Continuous H := continuous_const.sub (continuous_const.matrix_mul ha)
  have heq : H (x,x) = 0 := by
    simp only [H,B,hd,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),sub_self]
  have hn' : (0 : K) < n := by exact_mod_cast hn
  have hsmall : ∀ᶠ p in 𝓝 (x,x), (A p).det ≠ 0 ∧
      ∀ i j, |H p i j| < 1 / (2 * (n : K)) := by
    apply Eventually.and
    · exact ha.matrix_det.continuousAt.eventually_ne (by rw [hd]; exact hr)
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply (tendsto_order.mp ((hc.matrix_elem i j).abs.tendsto (x,x))).2
    rw [heq,Matrix.zero_apply,abs_zero]
    positivity
  obtain ⟨r,rp,h⟩ := cube_small hsmall
  refine ⟨r,rp,?_,fun z hz => hd z ▸ (h z hz z hz).1⟩
  intro z hz w hw d hd' hwz i
  have hv := small_mulVec (z := z-w) hn (h z hz w hw).2 hd' hwz i
  rw [show systemAt f e P z - systemAt f e P w = _ from hs z w]
  simpa only [H,B,sub_mulVec,one_mulVec,mulVec_mulVec] using hv

end TarskiDC.Reg
#print axioms TarskiDC.Reg.inverse_estimate
