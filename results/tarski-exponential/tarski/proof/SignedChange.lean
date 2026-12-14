import SignedCover

/-! Compare nearby counts on a fixed finite set of branch labels. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n : ℕ}
    {C : Set (Fin n → K)} {p : Fin n} {q : K}

def Stable (W : Bool → Set (Fin n → K)) (q : K) (x : Fin n → K) (γ : K → Fin n → K) :=
  ∀ᶠ t in 𝓝 q, (t ≤ q → ∀ b, x ∈ W b → γ t ∈ W b) ∧
    (q ≤ t → ∀ b, γ t ∈ W b → x ∈ W b)

def Falls (W : Bool → Set (Fin n → K)) (q : K) (x : Fin n → K) (γ : K → Fin n → K) :=
  (∃ b, x ∉ W b ∧ ∀ᶠ t in 𝓝[<] q, γ t ∈ W b) ∨
  (∃ b, x ∈ W b ∧ ∀ᶠ t in 𝓝[>] q, γ t ∉ W b)

def labels (F : ∀ z : ↥(fiber C p q), Chart C p q z.val) (W : Bool → Set (Fin n → K))
    (t : K) : Set (↥(fiber C p q) × Bool) := {u | (F u.1).path t ∈ W u.2}

theorem labels_count (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite) (F : ∀ z : ↥(fiber C p q), Chart C p q z.val)
    (W : Bool → Set (Fin n → K)) :
    ∀ᶠ t in 𝓝 q, (labels F W t).ncard = count C p W t := by
  filter_upwards [charts_cover a dc hc hfin F] with t ht
  obtain ⟨hi,hz,hs⟩ := ht
  refine Set.ncard_congr (fun u _ => ((F u.1).path t, u.2)) ?_ ?_ ?_
  · exact fun u hu => ⟨hz u.1,hu⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ _ _ he
    exact Prod.ext (hi (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨x,b⟩ ⟨hx,hw⟩
    obtain ⟨z,rfl⟩ := hs x hx
    exact ⟨(z,b),hw,rfl⟩

variable {F : ∀ z : ↥(fiber C p q), Chart C p q z.val} {W : Bool → Set (Fin n → K)}

omit [L.Structure K] [IsOrderedRing K] [OrderTopology K] in
theorem labels_mono (hfin : (fiber C p q).Finite)
    (h : ∀ z, Stable W q z.val (F z).path) :
    ∀ᶠ t in 𝓝 q, (t ≤ q → labels F W q ⊆ labels F W t) ∧
      (q ≤ t → labels F W t ⊆ labels F W q) := by
  let : Fintype ↥(fiber C p q) := hfin.fintype
  filter_upwards [eventually_all.mpr h] with t ht
  constructor
  · rintro hle ⟨z,b⟩ hz
    change (F z).path q ∈ W b at hz
    rw [(F z).through] at hz
    exact (ht z).1 hle b hz
  · rintro hle ⟨z,b⟩ hz
    change (F z).path q ∈ W b
    rw [(F z).through]
    exact (ht z).2 hle b hz

theorem local_decrease (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite) (h : ∀ z, Stable W q z.val (F z).path) :
    LocalDecrease (count C p W) q := by
  let : Fintype ↥(fiber C p q) := hfin.fintype
  have he := labels_count a dc hc hfin F W
  filter_upwards [labels_mono hfin h, he] with t ht hcount
  rw [← he.self_of_nhds, ← hcount]
  exact ⟨fun ht' => Set.ncard_le_ncard (ht.1 ht'), fun ht' => Set.ncard_le_ncard (ht.2 ht')⟩

theorem local_jump (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite) (h : ∀ z, Stable W q z.val (F z).path)
    (z : ↥(fiber C p q)) (hz : Falls W q z.val (F z).path) :
    Jump (count C p W) q := by
  let : Fintype ↥(fiber C p q) := hfin.fintype
  have he := labels_count a dc hc hfin F W
  have hm := (labels_mono hfin h).and he
  rcases hz with ⟨b,hb,hbb⟩|⟨b,hb,hbb⟩
  · left
    filter_upwards [hbb,hm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    rw [← he.self_of_nhds, ← h₂.2]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨h₂.1.1 (show t < q from h₃).le, fun h' => hb ?_⟩
    have htag : (F z).path q ∈ W b := h' (show (z,b) ∈ labels F W t from h₁)
    rwa [(F z).through] at htag
  · right
    filter_upwards [hbb,hm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    rw [← he.self_of_nhds, ← h₂.2]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨h₂.1.2 (show q < t from h₃).le, fun h' => h₁ ?_⟩
    have htag : (z,b) ∈ labels F W q := by
      change (F z).path q ∈ W b
      rwa [(F z).through]
    exact h' htag

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.local_jump
