import SignedCount

/-! Uniform coverage of nearby fibers by local charts, via nested DC
compactness. The domain is closed and contained in a fixed box. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n : ℕ}
    {C : Set (Fin n → K)} {p : Fin n} {q : K}

def CompactData (C : Set (Fin n → K)) : Prop :=
  (Set.univ : Set K).Definable L C ∧ IsClosed C ∧
    ∃ (l u : Fin n → K), ∀ x ∈ C, ∀ i, l i ≤ x i ∧ x i ≤ u i

theorem eventual_subset (a : Agrees K) (dc : DC K) (hc : CompactData C)
    {V : Set (Fin n → K)} (hv : (Set.univ : Set K).Definable L V)
    (ho : IsOpen V) (hcov : fiber C p q ⊆ V) : ∀ᶠ t in 𝓝 q, fiber C p t ⊆ V := by
  let S := fun u : K => {x | x ∈ C ∧ x ∉ V ∧ |x p - q| ≤ u}
  have hs : Nested.Family S := by
    let i := (Sum.inr : Fin n → Fin 1 ⊕ Fin n)
    exact Defs.conj (hc.1.preimage_comp i) (Defs.conj (hv.compl.preimage_comp i)
      (Defs.absle a (Defs.sub a (Defs.var (i p)) (Defs.const q)) (Defs.var (Sum.inl 0))))
  have hcl (u : K) : IsClosed (S u) :=
    hc.2.1.inter (ho.isClosed_compl.inter
      (isClosed_le ((continuous_apply p).sub continuous_const).abs continuous_const))
  by_cases h : ∀ u : K, 0 < u → (S u).Nonempty
  · obtain ⟨l,b,hbox⟩ := hc.2.2
    obtain ⟨x,hx⟩ := Nested.intersection a dc hs h
      (fun _ _ _ h y hy => ⟨hy.1,hy.2.1,hy.2.2.trans h⟩)
      (fun _ _ y hy => hbox y hy.1) (fun u _ => hcl u)
    have he : x p = q := by
      by_contra he'
      have hp := abs_pos.mpr (sub_ne_zero.mpr he')
      exact (half_lt_self hp).not_ge (hx _ (half_pos hp)).2.2
    exact ((hx 1 one_pos).2.1 (hcov ⟨(hx 1 one_pos).1,he⟩)).elim
  · obtain ⟨u,hh⟩ := not_forall.mp h
    obtain ⟨hu,he⟩ := _root_.not_imp.mp hh
    filter_upwards [eventually_abs_sub_lt q hu] with t ht
    rintro x ⟨hx,hp⟩
    by_contra h'
    exact he ⟨x,hx,h',by rw [hp]; exact ht.le⟩

structure Chart (C : Set (Fin n → K)) (p : Fin n) (q : K) (x : Fin n → K) where
  path : K → Fin n → K
  radius : K
  pos : 0 < radius
  through : path q = x
  cont : ContinuousAt path q
  local_data : ∀ᶠ t in 𝓝 q, path t ∈ fiber C p t ∧
    ∀ y ∈ fiber C p t, (∀ i, |y i - x i| < radius) → path t = y

theorem charts_cover (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite)
    (F : ∀ z : ↥(fiber C p q), Chart C p q z.val) :
    ∀ᶠ t in 𝓝 q, Function.Injective (fun z => (F z).path t) ∧
      (∀ z, (F z).path t ∈ fiber C p t) ∧
      (∀ x ∈ fiber C p t, ∃ z, (F z).path t = x) := by
  classical
  let A := ↥(fiber C p q)
  let : Fintype A := hfin.fintype
  let V := {y : Fin n → K | ∃ z : A, ∀ i, |y i - z.val i| < (F z).radius}
  have hv : (Set.univ : Set K).Definable L V := by
    apply exists_idx
    intro z
    apply Defs.allIdx
    intro i
    simp only [abs_lt]
    have lt_def {u v : (Fin n → K) → K} (hu : Defs.Td u) (hw : Defs.Td v) :
        Defs.D fun x => u x < v x := by
      simpa only [Defs.D, Set.compl_ofPred, not_le] using (Defs.le a hw hu).compl
    have hd := Defs.sub a (Defs.var (α := Fin n) i) (Defs.const (z.val i))
    exact Defs.conj (lt_def (Defs.const _) hd) (lt_def hd (Defs.const _))
  have ho : IsOpen V := by
    simp only [V, Set.ofPred_exists, Set.ofPred_forall]
    exact isOpen_iUnion fun z => isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hcov : fiber C p q ⊆ V := by
    intro x hx
    exact ⟨⟨x,hx⟩, fun i => by simpa using (F ⟨x,hx⟩).pos⟩
  have hinj : ∀ᶠ t in 𝓝 q, Function.Injective (fun z => (F z).path t) := by
    suffices hh : ∀ᶠ t in 𝓝 q, ∀ (z y : A), (F z).path t = (F y).path t → z = y by
      exact hh.mono fun _ h _ _ => h _ _
    refine eventually_all.mpr fun z => eventually_all.mpr fun y => ?_
    by_cases he : z = y
    · exact Eventually.of_forall fun _ _ => he
    have hne : (F z).path q ≠ (F y).path q := by
      rw [(F z).through,(F y).through]
      exact fun h => he (Subtype.ext h)
    exact (((F z).cont.ne_iff_eventually_ne (F y).cont).mp hne).mono fun _ h hv => (h hv).elim
  filter_upwards [hinj,eventual_subset a dc hc hv ho hcov,
    eventually_all.mpr (fun z => (F z).local_data)] with t hi hcov' ht
  refine ⟨hi, fun z => (ht z).1, fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := hcov' hx
  exact ⟨z, (ht z).2 x hx hz⟩

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.charts_cover
