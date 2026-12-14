import DefTerms
import Cuts

/-!
Nested definable compactness over the ordered fields of the DC scheme.
A single definable family is indexed by t > 0 and shrinks towards zero.
The construction chooses one eventual lower-bound cut per coordinate.
No Archimedean hypothesis, countable cofinality, or definable choice.
-/

noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology
namespace TarskiDC.Nested
open TarskiDC.Defs

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} {S : K → Set (Fin n → K)} {lo hi : Fin n → K}

abbrev Family (S : K → Set (Fin n → K)) :=
  (Set.univ : Set K).Definable L
    {v : Fin 1 ⊕ Fin n → K | v ∘ Sum.inr ∈ S (v (.inl 0))}

def narrow (S : K → Set (Fin n → K)) (s : Finset (Fin n)) (a : Fin n → K)
    (t : K) : Set (Fin n → K) :=
  {x | x ∈ S t ∧ ∀ i : ↥s, |x i - a i| ≤ t}

def cut (S : K → Set (Fin n → K)) (i : Fin n) : Set K :=
  {b | ∃ t : K, 0 < t ∧ ∀ x ∈ S t, b ≤ x i}

theorem narrow_def (ha : Agrees K) (hs : Family S)
    (s : Finset (Fin n)) (a : Fin n → K) : Family (narrow S s a) := by
  apply conj hs
  apply allIdx
  intro i
  exact absle ha (sub ha (var (Sum.inr i.val)) (const (a i))) (var (Sum.inl 0))

theorem cut_def (ha : Agrees K) (hs : Family S) (i : Fin n) :
    (Set.univ : Set K).Definable₁ L (cut S i) := by
  let p (v t : Fin 1 → K) := 0 < t 0 ∧ ∀ x ∈ S (t 0), v 0 ≤ x i
  have hp : D fun v : Fin 1 → K => ∃ t, p v t := by
    apply someVec p
    apply conj
    · simpa only [D, Set.compl_ofPred, not_le, Function.comp_apply] using
        (le ha (var (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) (const 0)).compl
    · apply allVec (fun (v : (Fin 1 ⊕ Fin 1) → K) x => x ∈ S (v (.inr 0)) →
        v (.inl 0) ≤ x i)
      apply impl
      · exact hs.preimage_comp
          (Sum.map (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) (id : Fin n → Fin n))
      · exact le ha (var (Sum.inl (Sum.inl 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n))
          (var (Sum.inr i : (Fin 1 ⊕ Fin 1) ⊕ Fin n))
  unfold Set.Definable₁
  unfold D at hp
  convert hp using 1
  ext v
  exact ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨t, ht⟩ => ⟨t 0, ht⟩⟩

variable (ha : Agrees K) (dc : DC K) (hs : Family S)
    (hne : ∀ t : K, 0 < t → (S t).Nonempty)
    (hmono : ∀ u t : K, 0 < u → u ≤ t → S u ⊆ S t)
    (hbox : ∀ t : K, 0 < t → ∀ x ∈ S t, ∀ i, lo i ≤ x i ∧ x i ≤ hi i)

include ha dc hs hne hmono hbox

/-- Successively tighten the family around each coordinate in a finite list. -/
theorem tighten (s : Finset (Fin n)) :
    ∃ a : Fin n → K, ∀ t : K, 0 < t → (narrow S s a t).Nonempty := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun t ht => ?_⟩
    obtain ⟨x, hx⟩ := hne t ht
    exact ⟨x, hx, fun i => False.elim (Finset.notMem_empty i.val i.property)⟩
  | @insert i s his ih =>
    obtain ⟨a, hnear⟩ := ih
    have hlow : lo i ∈ cut (narrow S s a) i :=
      ⟨1, one_pos, fun x hx => (hbox 1 one_pos x hx.1 i).1⟩
    have hhigh : hi i ∈ upperBounds (cut (narrow S s a) i) := by
      rintro b ⟨t, ht, hb⟩
      obtain ⟨x, hx⟩ := hnear t ht
      exact (hb x hx).trans (hbox t ht x hx.1 i).2
    obtain ⟨b, hb⟩ := definable_lub ha dc (cut_def ha (narrow_def ha hs s a) i)
      ⟨_, hlow⟩ ⟨_, hhigh⟩
    refine ⟨Function.update a i b, fun t ht => ?_⟩
    have hlt : ∃ c ∈ cut (narrow S s a) i, b - t < c := by
      by_contra! h
      exact (sub_lt_self b ht).not_ge (hb.2 h)
    obtain ⟨c, ⟨r, hr, hc⟩, hbc⟩ := hlt
    let u := min r t
    have hu : 0 < u := lt_min hr ht
    have hur : u ≤ r := min_le_left _ _
    have hut : u ≤ t := min_le_right _ _
    have hsmall : ∃ x ∈ narrow S s a u, x i < b + t := by
      by_contra! h
      exact (lt_add_of_pos_right b ht).not_ge (hb.1 ⟨u, hu, h⟩)
    obtain ⟨x, hx, hxi⟩ := hsmall
    have hcx := hc x ⟨hmono u r hu hur hx.1, fun j => (hx.2 j).trans hur⟩
    refine ⟨x, hmono u t hu hut hx.1, ?_⟩
    rintro ⟨j, hj⟩
    change |x j - Function.update a i b j| ≤ t
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [Function.update_self, abs_le]
      constructor <;> linarith only [hbc, hcx, hxi]
    · rw [Function.update_of_ne (show j ≠ i from fun he => his (he ▸ h))]
      exact (hx.2 ⟨j, h⟩).trans hut

/-- The same point is approximated in all fibers, without any topology instances. -/
theorem cluster :
    ∃ a : Fin n → K, ∀ t : K, 0 < t → ∃ x ∈ S t, ∀ i, |x i - a i| ≤ t := by
  obtain ⟨a, h⟩ := tighten ha dc hs hne hmono hbox Finset.univ
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨x, hx⟩ := h t ht
  exact ⟨x, hx.1, fun i => hx.2 ⟨i, Finset.mem_univ i⟩⟩

/-- Nonempty intersection for any nested definable family of nonempty
closed subsets of a fixed bounded box in the product order topology. -/
theorem intersection [TopologicalSpace K] [OrderTopology K]
    (hclosed : ∀ t : K, 0 < t → IsClosed (S t)) :
    ∃ a : Fin n → K, ∀ t : K, 0 < t → a ∈ S t := by
  obtain ⟨a, h⟩ := cluster ha dc hs hne hmono hbox
  choose! x hx hxa using h
  have hlim : Tendsto x (𝓝[>] (0 : K)) (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ht
      linarith only [ht.2, (abs_le.mp (hxa t ht.1 i)).1]
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ht
      linarith only [ht.2, (abs_le.mp (hxa t ht.1 i)).2]
  refine ⟨a, fun t ht => (hclosed t ht).mem_of_tendsto hlim ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu
  exact hmono u t hu.1 hu.2.le (hx u hu.1)

end TarskiDC.Nested

#print axioms TarskiDC.Nested.cluster
#print axioms TarskiDC.Nested.intersection
