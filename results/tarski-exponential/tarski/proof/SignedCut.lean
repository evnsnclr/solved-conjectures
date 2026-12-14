import RegularPassage

/-!
Signed fiber counts in a DC field. Integer thresholds are definable
even without a uniform bound on fiber cardinalities. A strict jump
separated from the smaller field on both sides is impossible.
-/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {M K : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K]

def CountDef (K : Type) [L.Structure K] (I : K → ℕ) : Prop :=
  ∀ k : ℕ, (Set.univ : Set K).Definable₁ L {x | k ≤ I x}

def Wide (f : M →+* K) (q : K) : Prop :=
  (∀ x, f x < q → ∃ y, f x < f y ∧ f y < q) ∧
  (∀ x, q < f x → ∃ y, q < f y ∧ f y < f x)

section topology
variable [TopologicalSpace K] [OrderTopology K]

def LocalDecrease (I : K → ℕ) (q : K) : Prop :=
  ∀ᶠ t in 𝓝 q, (t ≤ q → I q ≤ I t) ∧ (q ≤ t → I t ≤ I q)

def Jump (I : K → ℕ) (q : K) : Prop :=
  (∀ᶠ t in 𝓝[<] q, I q < I t) ∨ (∀ᶠ t in 𝓝[>] q, I t < I q)

theorem global_decrease [L.Structure K] (a : Agrees K) (dc : DC K)
    {I : K → ℕ} (hd : CountDef K I) {l r : K}
    (hloc : ∀ q ∈ Set.Icc l r, LocalDecrease I q) : AntitoneOn I (Set.Icc l r) := by
  intro x hx y hy hxy
  by_contra! ht
  let S : Set K := {u | u ∈ Set.Icc x y ∧ ¬ I y ≤ I u}
  have ds : (Set.univ : Set K).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const x) (Defs.var (0 : Fin 1)))
      (Defs.le a (Defs.var (0 : Fin 1)) (Defs.const y))) (hd (I y)).compl
  have hxs : x ∈ S := ⟨⟨le_rfl, hxy⟩, ht.not_ge⟩
  obtain ⟨s,hs⟩ := definable_lub a dc ds ⟨x,hxs⟩ ⟨y,fun _ h => h.1.2⟩
  have hxs' := hs.1 hxs
  have hsy : s ≤ y := hs.2 (fun _ h => h.1.2)
  obtain ⟨u,v,⟨hu,hv⟩,hdec⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hloc s ⟨hx.1.trans hxs', hsy.trans hy.2⟩)
  by_cases h : I y ≤ I s
  · apply hu.not_ge
    apply hs.2
    intro z hz
    by_contra! hz'
    have hzs := hs.1 hz
    exact hz.2 (h.trans ((hdec ⟨hz',hzs.trans_lt hv⟩).1 hzs))
  · have hlt : s < y := hsy.lt_of_ne (fun e => h (by rw [e]))
    obtain ⟨w,hsw,hw⟩ := exists_between (lt_min hlt hv)
    obtain ⟨hwy,hwv⟩ := lt_min_iff.mp hw
    have hi := (hdec ⟨hu.trans hsw,hwv⟩).2 hsw.le
    exact hsw.not_ge (hs.1 ⟨⟨hxs'.trans hsw.le,hwy.le⟩,fun h' => h (h'.trans hi)⟩)

theorem jump_threshold {I : K → ℕ} {l r q : K} (h : AntitoneOn I (Set.Icc l r))
    (hl : l < q) (hr : q < r) (hj : Jump I q) :
    ∃ k : ℕ, (∀ x ∈ Set.Icc l r, x < q → k ≤ I x) ∧
      (∀ x ∈ Set.Icc l r, q < x → I x < k) := by
  have hq : q ∈ Set.Icc l r := ⟨hl.le,hr.le⟩
  rcases hj with hj|hj
  · refine ⟨I q + 1,?_,fun x hx hx' => Nat.lt_succ_of_le (h hq hx hx'.le)⟩
    intro x hx hx'
    obtain ⟨t,ht,hxt⟩ := (hj.and (show ∀ᶠ t in 𝓝[<] q, x < t ∧ t < q from
      Ioo_mem_nhdsLT hx')).exists
    exact Nat.succ_le_of_lt (ht.trans_le
      (h hx ⟨hx.1.trans hxt.1.le,(hxt.2.trans hr).le⟩ hxt.1.le))
  · refine ⟨I q,fun x hx hx' => h hx hq hx'.le,?_⟩
    intro x hx hx'
    obtain ⟨t,ht,hxt⟩ := (hj.and (show ∀ᶠ t in 𝓝[>] q, q < t ∧ t < x from
      Ioo_mem_nhdsGT hx')).exists
    exact (h ⟨(hl.trans hxt.1).le,hxt.2.le.trans hx.2⟩ hx hxt.2.le).trans_lt ht

/-- A jump bracketed by smaller-model parameters realizes its cut in
the smaller field. Local decrease is only needed in the upper field. -/
theorem descend_jump [L.Structure M] [L.Structure K]
    (a : Agrees M) (b : Agrees K) (dm : DC M) (dk : DC K)
    (f : M →+* K) (hf : StrictMono f) {J : M → ℕ} {I : K → ℕ}
    (hdm : CountDef M J) (hdk : CountDef K I) (he : ∀ x, J x = I (f x))
    {l r : M} {q : K} (hl : f l < q) (hr : q < f r) (hw : Wide f q)
    (hloc : ∀ z ∈ Set.Icc (f l) (f r), LocalDecrease I z) (hj : Jump I q) :
    ∃ x, f x = q := by
  obtain ⟨k,hlo,hhi⟩ := jump_threshold (global_decrease b dk hdk hloc) hl hr hj
  let S : Set M := {x | x ∈ Set.Icc l r ∧ k ≤ J x}
  have ds : (Set.univ : Set M).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var (0 : Fin 1)))
      (Defs.le a (Defs.var (0 : Fin 1)) (Defs.const r))) (hdm k)
  have hlr := (hl.trans hr).le
  have hlS : l ∈ S := ⟨⟨le_rfl,hf.le_iff_le.mp hlr⟩,
    by rw [he]; exact hlo _ ⟨le_rfl,hlr⟩ hl⟩
  obtain ⟨s,hs⟩ := definable_lub a dm ds ⟨l,hlS⟩ ⟨r,fun _ h => h.1.2⟩
  refine ⟨s,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨t,ht,hst⟩ := hw.2 _ h
    apply hst.not_ge
    apply hf.monotone
    apply hs.2
    intro x hx
    apply hf.le_iff_le.mp
    by_contra! htx
    have h' := hhi (f x) ⟨hf.monotone hx.1.1,hf.monotone hx.1.2⟩ (ht.trans htx)
    rw [← he] at h'
    exact h'.not_ge hx.2
  · by_contra! h
    obtain ⟨t,hst,ht⟩ := hw.1 _ h
    have hlt := (hf.monotone (hs.1 hlS)).trans hst.le
    have htr := (ht.trans hr).le
    have htS : t ∈ S := ⟨⟨hf.le_iff_le.mp hlt,hf.le_iff_le.mp htr⟩,
      by rw [he]; exact hlo _ ⟨hlt,htr⟩ ht⟩
    exact hst.not_ge (hf.monotone (hs.1 htS))

end topology
end TarskiDC.Reg.Signed

#print axioms TarskiDC.Reg.Signed.descend_jump
