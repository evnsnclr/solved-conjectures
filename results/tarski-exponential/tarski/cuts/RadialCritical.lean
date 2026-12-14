import RadialCore

/-!
Exceptional points of the radial projection have a regular presentation
over the coefficient field. Otherwise their invariant locus has constant
size along local paths. The maximum of the free coordinate on a sphere
would contradict the existence of such a path. Conversely, every level
of a polynomial projection avoiding radial critical points consists
entirely of regular points, by minimizing size on an invariant locus.
-/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n)
    [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)

include ha dc hE hP hk hr

theorem radial_regular {x : Fin n → K} (hx : x ∈ curve f E P k)
    (hc : ev f E (radial P k) x = 0) : RegularOn f E s x := by
  by_contra hn
  obtain ⟨S, hxS, hd, hcl, _, hpath, hrel⟩ :=
    invariant_locus f P k ha dc hE hP hk hr hx hn
  have hrad (y) (hy : y ∈ S) : ev f E (radial P k) y = 0 :=
    hrel y hy _ (clean_D s hP k (clean_size s)) hc
  let T : Set (Fin n → K) := {y | y ∈ S ∧ size y = size x}
  have ht : CompactData T := by
    exact ⟨hd.inter (defeq_term ha (size_term ha) (Defs.const (size x))),
      hcl.inter (isClosed_eq size_cont continuous_const), fun _ => -(size x + 1),
      fun _ => size x + 1, fun _ hy => size_box hy.2.le⟩
  obtain ⟨a, haT, hmax⟩ := max_coord k ha dc ht ⟨x, hxS, rfl⟩
  obtain ⟨γ,h0,_,hg,hγ⟩ := hpath a haT.1
  obtain ⟨r,hp,hall⟩ := symm_interval hγ
  have hdef : Unary (fun t => size (γ t)) := by
    simpa only [ev_size] using ev_path_def f ha γ hg (sizePoly : Poly M n)
  have hflat (t) (ht : t ∈ Set.Icc 0 r) : Deriv (fun u => size (γ u)) t 0 := by
    obtain ⟨htS,_,htd⟩ := hall t ⟨(neg_nonpos.mpr hp.le).trans ht.1, ht.2⟩
    rwa [hrad _ htS, zero_div] at htd
  obtain ⟨_,_,he⟩ := mvt (g := fun t => size (γ t)) (dg := fun _ => 0)
    ha dc hdef hp hflat
  rw [zero_mul, sub_eq_zero, h0] at he
  obtain ⟨hrS,hk',_⟩ := hall r ⟨(neg_nonpos.mpr hp.le).trans hp.le, le_rfl⟩
  have hle := hmax (γ r) ⟨hrS, he.trans haT.2⟩
  rw [hk'] at hle
  exact (lt_add_of_pos_right _ hp).not_ge hle

theorem regular_off_critical_values {g : Poly M n} (hg : Clean s g)
    (havoid : ∀ y ∈ curve f E P k, ev f E g y = 0 → ev f E (radial P k) y ≠ 0)
    {x : Fin n → K} (hx : x ∈ curve f E P k) (hz : ev f E g x = 0) :
    RegularOn f E s x := by
  by_contra hn
  obtain ⟨S, hxS, hd, hcl, hsub, hpath, hrel⟩ :=
    invariant_locus f P k ha dc hE hP hk hr hx hn
  let T : Set (Fin n → K) := {y | y ∈ S ∧ size y ≤ size x}
  have ht : CompactData T :=
    ⟨hd.inter (Defs.le ha (size_term ha) (Defs.const (size x))),
      hcl.inter (isClosed_le size_cont continuous_const), fun _ => -(size x + 1),
      fun _ => size x + 1, fun _ hy => size_box hy.2⟩
  obtain ⟨htd, htc, _, _, htbox⟩ := ht
  obtain ⟨a, haT, hmin⟩ := Extreme.minimum ha dc htbox ⟨x,hxS,le_rfl⟩ htd htc
    (Set.TermDefinable.definable_tupleGraph _ _ (size_term ha)) size_cont.continuousOn
  have low (y) (hy : y ∈ S) : size a ≤ size y := by
    rcases le_total (size y) (size x) with h|h
    · exact hmin y ⟨hy,h⟩
    · exact haT.2.trans h
  obtain ⟨γ,h0,_,_,hγ⟩ := hpath a haT.1
  have hm : IsLocalMin (fun t => size (γ t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : K), size (γ 0) ≤ size (γ t)
    rw [h0]
    exact hγ.mono fun _ h => low _ h.1
  have he := hγ.self_of_nhds.2.2.zero_of_min hm
  rw [h0] at he
  exact havoid _ (hsub haT.1) (hrel a haT.1 g hg hz)
    ((div_eq_zero_iff.mp he).resolve_right (hr _ (hsub haT.1)))

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.radial_regular
#print axioms TarskiDC.Reg.Signed.regular_off_critical_values
