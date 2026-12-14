import Solve

/-! A definable continuous local section of one target coordinate. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} {F : (Fin n → K) → Fin n → K} {B : Square K n}
  {x : Fin n → K} {r : K}

omit [LinearOrder K] [IsOrderedRing K] in
theorem single_apply_mul (B : Square K n) (k i : Fin n) (t : K) :
    B.mulVec (Pi.single k t) i = B i k * t := by
  rw [Matrix.mulVec_single]
  rfl

omit [LinearOrder K] [IsOrderedRing K] in
theorem shift_sub (x : Fin n → K) (k : Fin n) (u t : K) :
    x + Pi.single k u - (x + Pi.single k t) = Pi.single k (u-t) := by
  funext i
  by_cases h : i = k
  · simp [h]
  · simp [h]

variable [L.Structure K]

theorem defeq_term {α : Type} {p q : (α → K) → K} (a : Agrees K)
    (hp : Defs.Td p) (hq : Defs.Td q) : Defs.D fun v => p v = q v := by
  simp only [le_antisymm_iff]
  exact Defs.conj (Defs.le a hp hq) (Defs.le a hq hp)

theorem path_def (f : M →+* K) (a : Agrees K) (P : Fin n → Poly M n)
    (h : Estimate (systemAt f E P) B x r) (k : Fin n) (s : K) (γ : K → Fin n → K)
    (hg : ∀ t, |t| ≤ s → γ t ∈ cube x r ∧
      systemAt f E P (γ t) = systemAt f E P x + Pi.single k t)
    (ho : ∀ t, ¬ |t| ≤ s → γ t = x) (i : Fin n) : Unary (fun t => γ t i) := by
  let p (v : Option (Fin 1) → K) := |v (some 0)| ≤ s
  let q (v : Option (Fin 1) → K) (z : Fin n → K) :=
    z ∈ cube x r ∧ (∀ j, ev f E (P j) z = ev f E (P j) x + (Pi.single k (v (some 0)) : Fin n → K) j) ∧
      z i = v none
  have hp : Defs.D p := Defs.absle a (Defs.var (some 0)) (Defs.const s)
  have hq : Defs.D (fun v => ∃ z, q v z) := by
    apply Defs.someVec q
    apply Defs.conj
    · apply Defs.allIdx
      intro j
      exact Defs.absle a (Defs.sub a (Defs.var (Sum.inr j)) (Defs.const (x j))) (Defs.const r)
    apply Defs.conj
    · apply Defs.allIdx
      intro j
      refine defeq_term a (ev_term f a (P j) Sum.inr) (Defs.add a (Defs.const _) ?_)
      by_cases hj : j = k
      · subst j
        simp only [Pi.single_eq_same]
        exact Defs.var (Sum.inl (some 0))
      · simp only [Pi.single_eq_of_ne hj]
        exact Defs.const 0
    · exact defeq_term a (Defs.var (Sum.inr i)) (Defs.var (Sum.inl none))
  have hxo : Defs.D (fun v : Option (Fin 1) → K => x i = v none) :=
    defeq_term a (Defs.const _) (Defs.var none)
  unfold Unary Set.DefinableFun
  convert (hp.inter hq).union (hp.compl.inter hxo) using 1
  ext v
  change γ (v (some 0)) i = v none ↔
    (p v ∧ ∃ z, q v z) ∨ ¬p v ∧ x i = v none
  by_cases hv : p v
  · simp only [hv, true_and, not_true_eq_false,false_and,or_false]
    obtain ⟨hm,he⟩ := hg _ hv
    constructor
    · exact fun hi => ⟨_,hm,fun j => congrFun he j,hi⟩
    · rintro ⟨z,hz,heq,hi⟩
      rwa [h.inj hm hz (he.trans (funext heq).symm)]
  · simp only [hv,false_and,not_false_eq_true,true_and,false_or,ho _ hv]

variable [TopologicalSpace K] [OrderTopology K]

omit [L.Structure K] in
theorem shift_small (B : Square K n) (k : Fin n) (t : K) {ε : K} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ i, |B.mulVec (Pi.single k (u-t)) i| ≤ ε := by
  apply eventually_all.mpr
  intro i
  simp only [single_apply_mul]
  have h : Continuous (fun u => |B i k * (u-t)|) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).abs
  exact ((tendsto_order.mp (h.tendsto t)).2 ε (by simpa using hε)).mono fun _ hl => hl.le

omit [L.Structure K] in
theorem Estimate.path_continuous (h : Estimate F B x r) (k : Fin n) (γ : K → Fin n → K)
    (t : K) (hg : ∀ᶠ u in 𝓝 t, γ u ∈ cube x r ∧ F (γ u) = F x + Pi.single k u) :
    ContinuousAt γ t := by
  obtain ⟨ht,he⟩ := hg.self_of_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  have hb (ε : K) (hε : 0 < ε) : ∀ᶠ u in 𝓝 t, |γ u i - γ t i| < ε := by
    filter_upwards [hg,shift_small B k t (ε := ε/4) (by positivity)] with u hu hs
    have hw := h.close hu.1 ht (ε := ε / 4) (by rw [hu.2,he,shift_sub]; exact hs) i
    linarith only [hw,hε]
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [hb _ (sub_pos.mpr hl)] with u hu
    linarith only [(abs_lt.mp hu).1]
  · intro l hl
    filter_upwards [hb _ (sub_pos.mpr hl)] with u hu
    linarith only [(abs_lt.mp hu).2]

theorem inverse_path (f : M →+* K) (a : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (P : Fin n → Poly M n) (k : Fin n) (x : Fin n → K) (hr : (jac f E P x).det ≠ 0) :
    ∃ γ : K → Fin n → K, γ 0 = x ∧ (∀ i, Unary (fun t => γ t i)) ∧
      ∀ᶠ t in 𝓝 (0 : K), ContinuousAt γ t ∧ (jac f E P (γ t)).det ≠ 0 ∧
        systemAt f E P (γ t) = systemAt f E P x + Pi.single k t := by
  obtain ⟨r,rp,h,hr'⟩ := inverse_estimate f he P x (Fin.pos k) hr
  let F := systemAt f E P
  let B := (jac f E P x)⁻¹
  obtain ⟨s,sp,hs⟩ := interval_small (shift_small B k 0 (half_pos rp))
  simp only [sub_zero] at hs
  have hf (t : K) : ∃ z, (|t| ≤ s → z ∈ cube x r ∧ F z = F x + Pi.single k t) ∧
      (¬|t| ≤ s → z = x) := by
    by_cases ht : |t| ≤ s
    · obtain ⟨z,hz,hfz⟩ := solve_near f a dc P hr rp h (F x + Pi.single k t)
        (by change ∀ i, |B.mulVec (F x + Pi.single k t - F x) i| ≤ r/2
            rw [add_sub_cancel_left]
            exact hs t ht)
      exact ⟨z,fun _ => ⟨hz,hfz⟩,fun h' => (h' ht).elim⟩
    · exact ⟨x,fun h' => (ht h').elim,fun _ => rfl⟩
  choose γ hg ho using hf
  have hn : ∀ᶠ t in 𝓝 (0 : K), γ t ∈ cube x r ∧ F (γ t) = F x + Pi.single k t := by
    filter_upwards [eventually_abs_sub_lt 0 sp] with t ht
    exact hg t (by simpa using ht.le)
  refine ⟨γ,?_,path_def f a P h k s γ hg ho,?_⟩
  · obtain ⟨hz,hf'⟩ := hn.self_of_nhds
    exact h.inj hz (fun i => by simp [rp.le]) (by simpa using hf')
  · filter_upwards [hn,hn.eventually_nhds] with t ht hn'
    exact ⟨h.path_continuous k γ t hn',hr' _ ht.1,ht.2⟩

end TarskiDC.Reg
#print axioms TarskiDC.Reg.inverse_path
