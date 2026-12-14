import GeneralJac
import Extreme

/-!
The scalar mean value theorem for a definable function over a definably
complete ordered field. The interpretation of derivative is the field-valued
error estimate of GeneralJac. Differentiability at the endpoints is enough
to supply continuity on the closed interval.
-/

noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology

namespace TarskiDC.Reg

variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]
    {g dg : K → K} {x b a c : K}

private theorem deriv_neg (h : Deriv g x b) : Deriv (fun t => -g t) x (-b) := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := h ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  dsimp only
  rw [show -g y - -g x - -b * (y - x) = -(g y - g x - b * (y - x)) by ring, abs_neg]
  exact he y hy

private theorem deriv_shift (h : Deriv g x b) (u : K) :
    Deriv (fun t => g t - u * t) x (b - u) := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := h ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  dsimp only
  rw [show g y - u * y - (g x - u * x) - (b-u) * (y-x) =
      g y - g x - b * (y-x) by ring]
  exact he y hy

variable [TopologicalSpace K] [OrderTopology K]

theorem Deriv.continuousAt (h : Deriv g x b) : ContinuousAt g x := by
  obtain ⟨δ, hδ, he⟩ := h 1 one_pos
  have hc : ContinuousAt (fun y : K => |y-x|) x :=
    (continuousAt_id.sub continuousAt_const).abs
  have hd : ∀ᶠ y in 𝓝 x, |y-x| < δ :=
    hc.eventually (gt_mem_nhds (show |x-x| < δ by simpa using hδ))
  have bound (ε : K) (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |g y - g x| < ε := by
    have hc' : ContinuousAt (fun y : K => (1+|b|) * |y-x|) x :=
      continuousAt_const.mul hc
    have hz : (1+|b|) * |x-x| < ε := by simpa using hε
    filter_upwards [hd, hc'.eventually (gt_mem_nhds hz)] with y hy hsmall
    refine lt_of_le_of_lt ?_ hsmall
    calc
      |g y - g x| = |(g y - g x - b * (y-x)) + b * (y-x)| := by rw [sub_add_cancel]
      _ ≤ |g y - g x - b * (y-x)| + |b * (y-x)| := abs_add_le _ _
      _ ≤ 1 * |y-x| + |b * (y-x)| := add_le_add_left (he y hy) _
      _ = (1+|b|) * |y-x| := by rw [abs_mul, add_mul]
  apply tendsto_order.mpr
  constructor
  · intro u hu
    filter_upwards [bound _ (sub_pos.mpr hu)] with y hy
    linarith only [(abs_lt.mp hy).1]
  · intro u hu
    filter_upwards [bound _ (sub_pos.mpr hu)] with y hy
    linarith only [(abs_lt.mp hy).2]

theorem Deriv.zero_of_min (h : Deriv g x b) (hm : IsLocalMin g x) : b = 0 := by
  obtain ⟨l, r, ⟨hl, hr⟩, hmin⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {y | g x ≤ g y} ∈ 𝓝 x from hm)
  rcases lt_trichotomy b 0 with hb | hb | hb
  · obtain ⟨δ, hδ, he⟩ := h (-b / 2) (half_pos (neg_pos.mpr hb))
    obtain ⟨y, hy, hu⟩ := exists_between (lt_min hr (lt_add_of_pos_right x hδ))
    have hpos := sub_pos.mpr hy
    have hgt : g x ≤ g y := hmin ⟨hl.trans hy, (lt_min_iff.mp hu).1⟩
    have hsmall : |y-x| < δ := by
      rw [abs_of_pos hpos]
      linarith only [(lt_min_iff.mp hu).2]
    have hle := (abs_le.mp (he y hsmall)).2
    rw [abs_of_pos hpos] at hle
    linarith only [hle, hgt, mul_pos (neg_pos.mpr hb) hpos]
  · exact hb
  · obtain ⟨δ, hδ, he⟩ := h (b / 2) (half_pos hb)
    obtain ⟨y, hu, hy⟩ := exists_between (max_lt hl (sub_lt_self x hδ))
    have hneg := sub_neg.mpr hy
    have hgt : g x ≤ g y := hmin ⟨(max_lt_iff.mp hu).1, hy.trans hr⟩
    have hsmall : |y-x| < δ := by
      rw [abs_of_neg hneg]
      linarith only [(max_lt_iff.mp hu).2]
    have hle := (abs_le.mp (he y hsmall)).2
    rw [abs_of_neg hneg] at hle
    linarith only [hle, hgt, mul_neg_of_pos_of_neg hb hneg]

theorem Deriv.zero_of_max (h : Deriv g x b) (hm : IsLocalMax g x) : b = 0 :=
  neg_eq_zero.mp ((deriv_neg h).zero_of_min hm.neg)

variable [L.Structure K]

private theorem rolle_dc (ha : Agrees K) (dc : DC K)
    (hf : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => g (v 0)))
    (hac : a < c) (he : g a = g c)
    (hd : ∀ x ∈ Set.Icc a c, Deriv g x (dg x)) :
    ∃ x ∈ Set.Ioo a c, dg x = 0 := by
  let S : Set (Fin 1 → K) := {v | v 0 ∈ Set.Icc a c}
  have hs : (Set.univ : Set K).Definable L S :=
    Defs.conj (Defs.le ha (Defs.const a) (Defs.var 0))
      (Defs.le ha (Defs.var 0) (Defs.const c))
  have hbox : ∀ v ∈ S, ∀ i : Fin 1, a ≤ v i ∧ v i ≤ c := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv
  have hne : S.Nonempty := ⟨fun _ => a, le_rfl, hac.le⟩
  have hcl : IsClosed S := isClosed_Icc.preimage (continuous_apply 0)
  have hcont : ContinuousOn (fun v : Fin 1 → K => g (v 0)) S :=
    fun v hv => ((hd (v 0) hv).continuousAt.comp (f := fun w : Fin 1 → K => w 0)
      (continuous_apply 0).continuousAt).continuousWithinAt
  obtain ⟨l, hl, hmin⟩ := Extreme.minimum ha dc hbox hne hs hcl hf hcont
  obtain ⟨r, hr, hmax⟩ := Extreme.maximum ha dc hbox hne hs hcl hf hcont
  have low (y : K) (hy : y ∈ Set.Icc a c) : g (l 0) ≤ g y := hmin (fun _ => y) hy
  have high (y : K) (hy : y ∈ Set.Icc a c) : g y ≤ g (r 0) := hmax (fun _ => y) hy
  have endpoint (t : K) (ht : t ∈ Set.Icc a c) (hn : t ∉ Set.Ioo a c) :
      g t = g a := by
    rcases ht.1.eq_or_lt with e|h
    · exact congrArg g e.symm
    rcases ht.2.eq_or_lt with e|k
    · exact (congrArg g e).trans he.symm
    exact (hn ⟨h, k⟩).elim
  by_cases hi : l 0 ∈ Set.Ioo a c
  · refine ⟨l 0, hi, (hd _ hl).zero_of_min ?_⟩
    exact mem_of_superset (Icc_mem_nhds hi.1 hi.2) (fun y hy => low y hy)
  by_cases hj : r 0 ∈ Set.Ioo a c
  · refine ⟨r 0, hj, (hd _ hr).zero_of_max ?_⟩
    exact mem_of_superset (Icc_mem_nhds hj.1 hj.2) (fun y hy => high y hy)
  obtain ⟨z, haz, hzc⟩ := exists_between hac
  have hz : z ∈ Set.Icc a c := ⟨haz.le, hzc.le⟩
  have eq : g (r 0) = g (l 0) := (endpoint _ hr hj).trans (endpoint _ hl hi).symm
  refine ⟨z, ⟨haz, hzc⟩, (hd z hz).zero_of_min ?_⟩
  exact mem_of_superset (Icc_mem_nhds haz hzc) (fun y hy =>
    (high z hz).trans (eq.le.trans (low y hy)))

theorem mvt (ha : Agrees K) (dc : DC K)
    (hf : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => g (v 0)))
    (hac : a < c) (hd : ∀ x ∈ Set.Icc a c, Deriv g x (dg x)) :
    ∃ x ∈ Set.Ioo a c, g c - g a = dg x * (c - a) := by
  let u := (g c - g a) / (c - a)
  have he : u * (c - a) = g c - g a := div_mul_cancel₀ _ (sub_pos.mpr hac).ne'
  let q (t : K) := g t - u * t
  have hq : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => q (v 0)) := by
    have hsub : (Set.univ : Set K).DefinableFun L
        (fun v : Fin 2 → K => v 0 - u * v 1) :=
      Set.TermDefinable.definable_tupleGraph _ _
        (Defs.sub ha (Defs.var 0) (Defs.mul ha (Defs.const u) (Defs.var 1)))
    let F (v : Fin 1 → K) : Fin 2 → K := ![g (v 0), v 0]
    have hF : (Set.univ : Set K).DefinableMap L F := by
      intro i
      fin_cases i
      · exact hf
      · exact Set.DefinableFun.proj L (i := 0)
    exact hsub.comp (g := F) hF
  have heq : q a = q c := by unfold q; linarith only [he]
  obtain ⟨z, hz, hez⟩ := rolle_dc ha dc (g := q) (dg := fun x => dg x - u) hq hac heq
    (fun x hx => deriv_shift (hd x hx) u)
  exact ⟨z, hz, by rw [sub_eq_zero.mp hez, he]⟩

end TarskiDC.Reg

#print axioms TarskiDC.Reg.Deriv.continuousAt
#print axioms TarskiDC.Reg.Deriv.zero_of_min
#print axioms TarskiDC.Reg.Deriv.zero_of_max
#print axioms TarskiDC.Reg.mvt
