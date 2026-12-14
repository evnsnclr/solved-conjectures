import SignedChange

/-! The two available tags realize the integer jump weights shifted by
one. They distinguish both orientations, including points at a zero. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}

def marker (g J : (Fin n → K) → K) : Bool → Set (Fin n → K)
  | false => {x | 0 ≤ g x ∨ 0 < J x}
  | true => {x | g x < 0 ∧ 0 < J x}

theorem marker_def [L.Structure K] (a : Agrees K)
    {g J : (Fin n → K) → K} (hg : Defs.Td g) (hJ : Defs.Td J)
    (b : Bool) : (Set.univ : Set K).Definable L (marker g J b) := by
  have hp : Defs.D fun x => 0 < J x := by
    simpa only [Defs.D, Set.compl_ofPred, not_le] using (Defs.le a hJ (Defs.const 0)).compl
  cases b
  · exact (Defs.le a (Defs.const 0) hg).union hp
  · apply Defs.conj _ hp
    simpa only [Defs.D, Set.compl_ofPred, not_le] using (Defs.le a (Defs.const 0) hg).compl

variable [TopologicalSpace K] [OrderTopology K] {q : K}

theorem cross_pos {g : K → K} {b : K} (h : Deriv g q b) (hp : 0 < b) (hg : g q = 0) :
    ∀ᶠ t in 𝓝 q, (t < q → g t < 0) ∧ (q < t → 0 < g t) := by
  obtain ⟨δ,hδ,hs⟩ := h _ (half_pos hp)
  filter_upwards [eventually_abs_sub_lt q hδ] with t ht
  have he := hs t ht
  rw [hg,sub_zero] at he
  constructor
  · intro hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at he
    linarith only [(abs_le.mp he).2,mul_neg_of_pos_of_neg hp (sub_neg.mpr hlt)]
  · intro hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at he
    linarith only [(abs_le.mp he).1,mul_pos hp (sub_pos.mpr hlt)]

theorem cross_neg {g : K → K} {b : K} (h : Deriv g q b) (hp : b < 0) (hg : g q = 0) :
    ∀ᶠ t in 𝓝 q, (t < q → 0 < g t) ∧ (q < t → g t < 0) := by
  obtain ⟨δ,hδ,hs⟩ := h _ (half_pos (neg_pos.mpr hp))
  filter_upwards [eventually_abs_sub_lt q hδ] with t ht
  have he := hs t ht
  rw [hg,sub_zero] at he
  constructor
  · intro hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at he
    linarith only [(abs_le.mp he).1,mul_pos_of_neg_of_neg hp (sub_neg.mpr hlt)]
  · intro hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at he
    linarith only [(abs_le.mp he).2,mul_neg_of_neg_of_pos hp (sub_pos.mpr hlt)]

theorem pos_same {g : K → K} (hc : ContinuousAt g q) (h : g q ≠ 0) :
    ∀ᶠ t in 𝓝 q, (0 < g t ↔ 0 < g q) := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht
    exact iff_of_false ht.not_gt h.not_gt
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_true ht h

theorem marker_behavior {g J : (Fin n → K) → K} {x : Fin n → K} {γ : K → Fin n → K}
    (hc : Continuous g) (hj : Continuous J) (hx : J x ≠ 0)
    (hγ : γ q = x) (hcont : ContinuousAt γ q)
    (hd : g x = 0 → ∃ b : K, 0 < b ∧ Deriv (fun t => g (γ t)) q (b / J x)) :
    Stable (marker g J) q x γ ∧ (g x = 0 → Falls (marker g J) q x γ) := by
  have hsgn : ∀ᶠ t in 𝓝 q, 0 < J (γ t) ↔ 0 < J x := by
    simpa only [hγ] using pos_same (hj.continuousAt.comp' hcont) (by simpa [hγ] using hx)
  by_cases hzero : g x = 0
  · obtain ⟨b,hb,hder⟩ := hd hzero
    have h0 : g (γ q) = 0 := by rw [hγ,hzero]
    rcases lt_or_gt_of_ne hx with hneg|hpos
    · have hs := (cross_neg hder (div_neg_of_pos_of_neg hb hneg) h0).and hsgn
      constructor
      · filter_upwards [hs] with t ht
        constructor
        · intro hle i hi
          have hy : 0 ≤ g (γ t) := hle.eq_or_lt.elim (fun eq => eq.symm ▸ h0.ge)
            (fun hl => (ht.1.1 hl).le)
          cases i
          · exact Or.inl hy
          · exact (hneg.not_gt hi.2).elim
        · intro _ i hi
          cases i
          · exact Or.inl hzero.ge
          · exact (hneg.not_gt (ht.2.mp hi.2)).elim
      · intro _
        right
        refine ⟨false,Or.inl hzero.ge,?_⟩
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hgt
        exact fun h => h.elim (ht.1.2 hgt).not_ge (fun hz => hneg.not_gt (ht.2.mp hz))
    · have hs := (cross_pos hder (div_pos hb hpos) h0).and hsgn
      constructor
      · filter_upwards [hs] with t ht
        constructor
        · intro _ i hi
          cases i
          · exact Or.inr (ht.2.mpr hpos)
          · exact (hi.1.ne hzero).elim
        · intro hle i hi
          have hy : 0 ≤ g (γ t) := hle.eq_or_lt.elim (fun eq => eq ▸ h0.ge)
            (fun hl => (ht.1.2 hl).le)
          cases i
          · exact Or.inr hpos
          · exact (hi.1.not_ge hy).elim
      · intro _
        left
        refine ⟨true,fun h => h.1.ne hzero,?_⟩
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
        exact ⟨ht.1.1 hlt,ht.2.mpr hpos⟩
  · have hgn : ∀ᶠ t in 𝓝 q, g (γ t) < 0 ↔ g x < 0 := by
      simpa only [Pi.neg_apply,hγ,neg_pos] using pos_same (hc.continuousAt.comp' hcont).neg
        (by simpa [hγ] using hzero)
    refine ⟨?_, fun h => (hzero h).elim⟩
    filter_upwards [hsgn,hgn] with t ht hu
    have he (b : Bool) : γ t ∈ marker g J b ↔ x ∈ marker g J b := by
      cases b
      · exact or_congr (by rw [← not_lt,← not_lt,hu]) ht
      · exact and_congr hu ht
    exact ⟨fun _ i => (he i).mpr, fun _ i => (he i).mp⟩

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.marker_behavior
