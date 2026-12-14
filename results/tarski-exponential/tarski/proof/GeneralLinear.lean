import GeneralJac
import Extreme

/-! Definable homogeneous finite linear systems have no local nonzero
solution through zero. The argument uses one-dimensional extrema and the
mean value theorem over an arbitrary ordered DC field. -/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]

abbrev Unary (g : N → N) :=
  (Set.univ : Set N).DefinableFun L (fun v : Fin 1 → N => g (v 0))

structure ScalarRules (N : Type) [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] : Prop where
  cont : ∀ {g : N → N} {x b : N}, Deriv g x b → ContinuousAt g x
  min : ∀ {g : N → N} {x b : N}, Deriv g x b → IsLocalMin g x → b = 0
  mean : ∀ {g dg : N → N} {a c : N}, Unary g → a < c →
    (∀ x ∈ Set.Icc a c, Deriv g x (dg x)) →
      ∃ x ∈ Set.Ioo a c, g c - g a = dg x * (c-a)

omit [L.Structure N] in
theorem symm_interval {p : N → Prop} (h : ∀ᶠ t in 𝓝 (0:N), p t) :
    ∃ r : N, 0 < r ∧ ∀ t ∈ Set.Icc (-r) r, p t := by
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r, hr, hu⟩ := exists_between (lt_min (neg_pos.mpr ha) hb)
  refine ⟨r, hr, fun t ht => hab ?_⟩
  constructor
  · linarith only [ht.1, (lt_min_iff.mp hu).1]
  · exact ht.2.trans_lt (lt_min_iff.mp hu).2

theorem abs_max (ha : Agrees N) (dc : DC N) {g : N → N} (hg : Unary g) {r : N}
    (hr : 0 < r) (hc : ∀ t ∈ Set.Icc (-r) r, ContinuousAt g t) :
    ∃ t ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r, |g y| ≤ |g t| := by
  let S : Set (Fin 1 → N) := {x | |x 0| ≤ r}
  have hs : (Set.univ : Set N).Definable L S := Defs.absle ha (Defs.var 0) (Defs.const r)
  have hbox : ∀ x ∈ S, ∀ i : Fin 1, -r ≤ x i ∧ x i ≤ r := by
    intro x hx i
    rw [Subsingleton.elim i 0]
    exact abs_le.mp hx
  have hne : S.Nonempty := ⟨0, by simpa [S] using hr.le⟩
  have hcl : IsClosed S := isClosed_le (continuous_apply 0).abs continuous_const
  have hcont : ContinuousOn (fun x : Fin 1 → N => g (x 0)) S :=
    fun x hx => ((hc (x 0) (hbox x hx 0)).comp (f := fun v : Fin 1 → N => v 0) (continuous_apply 0).continuousAt).continuousWithinAt
  obtain ⟨a, ha', hmin⟩ := Extreme.minimum ha dc hbox hne hs hcl hg hcont
  obtain ⟨b, hb', hmax⟩ := Extreme.maximum ha dc hbox hne hs hcl hg hcont
  have bound (y : N) (hy : y ∈ Set.Icc (-r) r) :
      |g y| ≤ max |g (a 0)| |g (b 0)| := by
    have h : (fun _ : Fin 1 => y) ∈ S := abs_le.mpr hy
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (hmin _ h)), (hmax _ h).trans ((le_abs_self _).trans
        (le_max_right _ _))⟩
  rcases le_total |g (a 0)| |g (b 0)| with he|he
  · exact ⟨b 0, hbox b hb' 0, fun y hy => (bound y hy).trans (max_le he le_rfl)⟩
  · exact ⟨a 0, hbox a ha' 0, fun y hy => (bound y hy).trans (max_le le_rfl he)⟩

theorem mean_zero (R : ScalarRules N) {g dg : N → N} (hg : Unary g) (hg0 : g 0 = 0)
    {r : N} (hr : 0 < r) (hd : ∀ t ∈ Set.Icc (-r) r, Deriv g t (dg t))
    (t : N) (ht : t ∈ Set.Icc (-r) r) :
    ∃ z ∈ Set.Icc (-r) r, g t = dg z * t := by
  have hz : 0 ∈ Set.Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  rcases lt_trichotomy t 0 with h|h|h
  · obtain ⟨z, htz, e⟩ := R.mean (dg := dg) hg h (fun x hx => hd x
      ⟨ht.1.trans hx.1, hx.2.trans hz.2⟩)
    refine ⟨z, ⟨ht.1.trans htz.1.le, htz.2.le.trans hz.2⟩, ?_⟩
    rw [hg0, zero_sub, zero_sub, mul_neg] at e
    exact neg_inj.mp e
  · exact ⟨0, hz, by simp [h, hg0]⟩
  · obtain ⟨z, htz, e⟩ := R.mean (dg := dg) hg h (fun x hx => hd x
      ⟨hz.1.trans hx.1, hx.2.trans ht.2⟩)
    exact ⟨z, ⟨hz.1.trans htz.1.le, htz.2.le.trans ht.2⟩, by simpa [hg0] using e⟩

variable {m : ℕ}

theorem linear_zero (ha : Agrees N) (dc : DC N) (R : ScalarRules N)
    (u : Fin m → N → N) (B : Fin m → Fin m → N → N)
    (hud : ∀ i, Unary (u i)) (hu0 : ∀ i, u i 0 = 0)
    (hc : ∀ i j, ContinuousAt (B i j) 0)
    (hd : ∀ᶠ t in 𝓝 (0:N), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t)) :
    ∀ᶠ t in 𝓝 (0:N), ∀ i, u i t = 0 := by
  let C : N := (∑ i, ∑ j, |B i j 0|) + 1
  have hC : 0 < C := by unfold C; positivity
  have hclose : ∀ᶠ t in 𝓝 (0:N), ∀ i j, |B i j t| < C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h1 : |B i j 0| ≤ ∑ k, |B i k 0| :=
      Finset.single_le_sum (f := fun k => |B i k 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ k, |B i k 0|) ≤ ∑ l, ∑ k, |B l k 0| :=
      Finset.single_le_sum (f := fun l => ∑ k, |B l k 0|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    exact (hc i j).abs.eventually (gt_mem_nhds ((h1.trans h2).trans_lt
      (lt_add_of_pos_right _ one_pos)))
  have hs : ∀ᶠ t in 𝓝 (0:N), t * ((m:N) * C) < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp : (0:N) * ((m:N) * C) < 1))
  obtain ⟨r, hr, tall⟩ := symm_interval (hd.and (hclose.and hs))
  have hsmall := (tall r ⟨(neg_nonpos.mpr hr.le).trans hr.le, le_rfl⟩).2.2
  choose τ hτ hmax using fun i => abs_max ha dc (hud i) hr
    (fun t ht => R.cont ((tall t ht).1 i))
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  intro j
  by_contra hj
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |u k (τ k)|)
    ⟨j, Finset.mem_univ j⟩
  let A := |u i (τ i)|
  have hA : 0 < A :=
    (abs_pos.mpr hj).trans_le ((hmax j t ht).trans (hi j (Finset.mem_univ j)))
  obtain ⟨z, hz, he⟩ := mean_zero R (dg := fun s => ∑ k, B i k s * u k s) (hud i) (hu0 i)
    hr (fun s h => (tall s h).1 i) (τ i) (hτ i)
  have he' : A ≤ r * ((m:N)*C) * A := by
    calc
      A = |∑ k, B i k z * u k z| * |τ i| := by unfold A; rw [he, abs_mul]
      _ ≤ (∑ _ : Fin m, C * A) * r := by
        apply mul_le_mul _ (abs_le.mpr (hτ i)) (abs_nonneg _) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro k _
        rw [abs_mul]
        exact mul_le_mul ((tall z hz).2.1 i k).le
          ((hmax k z hz).trans (hi k (Finset.mem_univ k))) (abs_nonneg _) hC.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (mul_lt_of_lt_one_left hA hsmall).not_ge he'

end TarskiDC.Reg
#print axioms TarskiDC.Reg.linear_zero
