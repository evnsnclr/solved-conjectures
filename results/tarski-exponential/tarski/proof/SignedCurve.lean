import SignedSigns

/-! Definable compact truncations of a regular curve and the local signed
count of its intersections. The omitted row is the projection coordinate.
No finiteness or global tameness of definable sets is used here. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift TarskiContract
open scoped Topology

variable {M K : Type} [Field M] [Field K] {n : ℕ}
variable (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n)

def curve : Set (Fin n → K) := {x | ∀ i, i ≠ k → ev f d (P i) x = 0}
def size (x : Fin n → K) := ∑ i, x i ^ 2
def sizePoly : Poly M n := ∑ i : Fin n, X (.inl i) ^ 2

theorem ev_size (x : Fin n → K) : ev f d sizePoly x = size x := by
  simp [ev, graph, sizePoly, size]

theorem clean_size (s : Fin n → Bool) : Clean (M := M) s sizePoly := by
  simp [Clean, sizePoly]

theorem projected {x : Fin n → K} (hk : P k = X (.inl k)) (hx : x ∈ curve f d P k) :
    systemAt f d P x = Pi.single k (x k) := by
  funext i
  by_cases h : i = k
  · subst i; simp [systemAt,hk]
  · simp [systemAt,hx _ h,Pi.single_eq_of_ne h]

variable [LinearOrder K] [IsOrderedRing K]

def trunc (b : K) : Set (Fin n → K) := {x | x ∈ curve f d P k ∧ size x ≤ b}

theorem size_box {x : Fin n → K} {b : K} (hb : size x ≤ b) (i : Fin n) :
    -(b + 1) ≤ x i ∧ x i ≤ b + 1 := by
  have hi : x i ^ 2 ≤ b :=
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hb
  constructor <;> nlinarith [sq_nonneg (x i - 1),sq_nonneg (x i + 1),sq_nonneg (x i)]

variable [L.Structure K] (a : Agrees K)

theorem curve_def (ha : Agrees K) :
    (Set.univ : Set K).Definable L (curve f E P k) := by
  have h : Defs.D fun v : Fin n → K => ∀ i : {i // i ≠ k}, ev f E (P i.val) v = 0 := by
    apply Defs.allIdx
    intro i
    exact defeq_term ha (ev_term f ha (P i.val) id) (Defs.const 0)
  simpa only [curve,Defs.D, Subtype.forall] using h

theorem size_term (ha : Agrees K) : Defs.Td (size : (Fin n → K) → K) := by
  simpa only [Function.comp_id,ev_size] using ev_term (RingHom.id K) ha sizePoly (id : Fin n → Fin n)

theorem trunc_def (ha : Agrees K) (b : K) :
    (Set.univ : Set K).Definable L (trunc f E P k b) :=
  (curve_def f P k ha).inter (Defs.le ha (size_term ha) (Defs.const b))

variable [TopologicalSpace K] [OrderTopology K]
omit [L.Structure K] in
theorem size_cont : Continuous (size : (Fin n → K) → K) := by
  unfold size
  fun_prop

omit [L.Structure K] in
theorem curve_closed (hd : Continuous d) : IsClosed (curve f d P k) := by
  simp only [curve, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (ev_cont f d hd _) continuous_const

theorem trunc_data (ha : Agrees K) (he : ExpLaws (E : K → K)) (b : K) :
    CompactData (trunc f E P k b) :=
  ⟨trunc_def f P k ha b, (curve_closed f E P k (exp_cont he)).inter
    (isClosed_le size_cont continuous_const), fun _ => -(b+1), fun _ => b+1,
    fun _ hx => size_box hx.2⟩

theorem deriv_shift {g : K → K} {β : K} (h : Deriv g 0 β) (q : K) :
    Deriv (fun t => g (t-q)) q β := by
  intro ε hp
  obtain ⟨δ,hd,hs⟩ := h ε hp
  refine ⟨δ,hd,fun t ht => ?_⟩
  simpa only [sub_self,sub_zero] using hs (t-q) (by simpa using ht)

theorem chart_at (ha : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) {b q : K} {x : Fin n → K}
    (hx : x ∈ curve f E P k) (hq : x k = q) (hb : size x < b)
    (hr : (jac f E P x).det ≠ 0) :
    ∃ F : Chart (trunc f E P k b) k q x,
      ∀ p : Poly M n, Deriv (fun t => ev f E p (F.path t)) q
        (ev f E (D P k p) x / (jac f E P x).det) := by
  subst q
  obtain ⟨r,rp,h,_⟩ := inverse_estimate f he P x (Fin.pos k) hr
  obtain ⟨γ,h0,_,hg⟩ := inverse_path f ha dc he P k x hr
  have h0c := hg.self_of_nhds.1
  let η : K → Fin n → K := fun t => γ (t - x k)
  have hη : η (x k) = x := by simp [η,h0]
  have hs : Tendsto (fun t => t-x k) (𝓝 (x k)) (𝓝 (0 : K)) := by
    have ht : ContinuousAt (fun t : K => t - x k) (x k) := by fun_prop
    simpa only [sub_self] using ht.tendsto
  have hc : ContinuousAt η (x k) := by
    unfold ContinuousAt
    rw [hη]
    have ht := h0c.tendsto.comp hs
    rw [h0] at ht
    exact ht
  have hr' : ∀ᶠ t in 𝓝 (x k), η t ∈ cube x r := by
    apply eventually_all.mpr
    intro i
    have hi : Tendsto (fun t => η t i) (𝓝 (x k)) (𝓝 (x i)) := by
      simpa [hη] using ((continuous_apply i).continuousAt.comp' hc).tendsto
    exact (hi.eventually (eventually_abs_sub_lt (x i) rp)).mono fun _ hu => hu.le
  have hb' : ∀ᶠ t in 𝓝 (x k), size (η t) < b :=
    (size_cont.continuousAt.comp' hc).eventually (gt_mem_nhds (by simpa only [hη] using hb))
  refine ⟨⟨η,r,rp,hη,hc,?_⟩,?_⟩
  · filter_upwards [hs.eventually hg,hr', hb'] with t ht hrt hbt
    have heq : systemAt f E P (η t) = Pi.single k t := by
      rw [show systemAt f E P (η t) = _ from ht.2.2, projected f E P k hk hx]
      funext i
      by_cases h : i = k
      · subst i; simp
      · simp [Pi.single_eq_of_ne h]
    refine ⟨⟨⟨?_,hbt.le⟩,?_⟩,?_⟩
    · intro i hi
      simpa only [systemAt,Pi.single_eq_of_ne hi] using congrFun heq i
    · simpa [systemAt,hk] using congrFun heq k
    · intro y hy hy'
      apply h.inj hrt (show y ∈ cube x r from fun i => (hy' i).le)
      rw [heq, projected f E P k hk hy.1.1, hy.2]
  · intro p
    have hder := path_deriv f he P k γ x 0 h0c hg.self_of_nhds.2.1
      (hg.mono fun _ ht => ht.2.2) p
    rw [h0] at hder
    exact deriv_shift hder _

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.chart_at
