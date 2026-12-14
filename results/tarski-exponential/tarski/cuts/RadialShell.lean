import RadialCritical

/-!
A closed radial shell intersected with an interval of a polynomial
projection. If its points avoid the two endpoints of the projection
and the radial critical set, the shell reaches both bounding spheres.
Only extrema on the compact shell and local coordinate paths are used.
-/

noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology

variable {M K : Type} [Field M] [Field K] [L.Structure K]
    [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n)

def shell (g : Poly M n) (a b l r : K) : Set (Fin n → K) :=
  {x | x ∈ curve f E P k ∧ ev f E g x ∈ Set.Icc a b ∧ size x ∈ Set.Icc l r}

variable [TopologicalSpace K] [OrderTopology K]
    (ha : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)

include ha he in
theorem shell_compact (g : Poly M n) (a b l r : K) : CompactData (shell f P k g a b l r) := by
  refine ⟨?_, ?_, fun _ => -(r + 1), fun _ => r + 1, fun _ hy => size_box hy.2.2.2⟩
  · exact Defs.conj (curve_def f P k ha) (Defs.conj
      (Defs.conj (Defs.le ha (Defs.const a) (ev_term f ha g id))
        (Defs.le ha (ev_term f ha g id) (Defs.const b)))
      (Defs.conj (Defs.le ha (Defs.const l) (size_term ha))
        (Defs.le ha (size_term ha) (Defs.const r))))
  · exact (curve_closed f E P k (exp_cont he)).inter
      ((isClosed_Icc.preimage (ev_cont f E (exp_cont he) g)).inter
        (isClosed_Icc.preimage size_cont))

include ha dc he hk hr

theorem radial_extremum {x : Fin n → K} (hx : x ∈ curve f E P k)
    (hm : (∀ᶠ y in 𝓝 x, y ∈ curve f E P k → size x ≤ size y) ∨
      (∀ᶠ y in 𝓝 x, y ∈ curve f E P k → size y ≤ size x)) :
    ev f E (radial P k) x = 0 := by
  obtain ⟨F, hF⟩ := chart_at f P k ha dc he hk hx (q := x k) rfl
    (lt_add_of_pos_right (size x) one_pos) (hr _ hx)
  have hd : Deriv (fun t => size (F.path t)) (x k)
      (ev f E (radial P k) x / (jac f E P x).det) := by
    simpa only [radial, ev_size] using hF (sizePoly : Poly M n)
  have hc : Tendsto F.path (𝓝 (x k)) (𝓝 x) := by
    simpa only [F.through] using F.cont.tendsto
  suffices h : ev f E (radial P k) x / (jac f E P x).det = 0 from
    (div_eq_zero_iff.mp h).resolve_right (hr _ hx)
  rcases hm with h|h
  · apply hd.zero_of_min
    change ∀ᶠ t in 𝓝 (x k), size (F.path (x k)) ≤ size (F.path t)
    rw [F.through]
    filter_upwards [hc.eventually h, F.local_data] with t ht hmem
    exact ht hmem.1.1.1
  · apply hd.zero_of_max
    change ∀ᶠ t in 𝓝 (x k), size (F.path t) ≤ size (F.path (x k))
    rw [F.through]
    filter_upwards [hc.eventually h, F.local_data] with t ht hmem
    exact ht hmem.1.1.1

theorem reach_both (g : Poly M n) (a b l r : K)
    (hint : ∀ x ∈ shell f P k g a b l r,
      ev f E g x ∈ Set.Ioo a b ∧ ev f E (radial P k) x ≠ 0)
    (hne : (shell f P k g a b l r).Nonempty) :
    (∃ x ∈ curve f E P k, ev f E g x ∈ Set.Icc a b ∧ size x = l) ∧
    (∃ x ∈ curve f E P k, ev f E g x ∈ Set.Icc a b ∧ size x = r) := by
  obtain ⟨hd,hc,_,_,hbox⟩ := shell_compact f P k ha he g a b l r
  have hdef : (Set.univ : Set K).DefinableFun L (size : (Fin n → K) → K) :=
    Set.TermDefinable.definable_tupleGraph _ _ (size_term ha)
  have near (x) (hx : x ∈ shell f P k g a b l r) :
      ∀ᶠ y in 𝓝 x, ev f E g y ∈ Set.Icc a b :=
    (ev_cont f E (exp_cont he) g).continuousAt.eventually
      (Icc_mem_nhds (hint _ hx).1.1 (hint _ hx).1.2)
  constructor
  · obtain ⟨x,hx,hmin⟩ := Extreme.minimum ha dc hbox hne hd hc hdef size_cont.continuousOn
    refine ⟨x,hx.1,hx.2.1,le_antisymm ?_ hx.2.2.1⟩
    by_contra! h
    apply (hint x hx).2
    apply radial_extremum f P k ha dc he hk hr hx.1
    left
    have hnear : ∀ᶠ y in 𝓝 x, l < size y := size_cont.continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [near x hx, hnear] with y hy hy'
    intro hcy
    rcases le_total (size y) r with hupper|hupper
    · exact hmin y ⟨hcy, hy, hy'.le, hupper⟩
    · exact hx.2.2.2.trans hupper
  · obtain ⟨x,hx,hmax⟩ := Extreme.maximum ha dc hbox hne hd hc hdef size_cont.continuousOn
    refine ⟨x,hx.1,hx.2.1,le_antisymm hx.2.2.2 ?_⟩
    by_contra! h
    apply (hint x hx).2
    apply radial_extremum f P k ha dc he hk hr hx.1
    right
    have hnear : ∀ᶠ y in 𝓝 x, size y < r := size_cont.continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [near x hx, hnear] with y hy hy'
    intro hcy
    rcases le_total l (size y) with hlower|hlower
    · exact hmax y ⟨hcy, hy, hlower, hy'.le⟩
    · exact hlower.trans hx.2.2.1

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.reach_both
