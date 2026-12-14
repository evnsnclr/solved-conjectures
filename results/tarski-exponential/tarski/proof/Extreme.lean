import Nested

/-!
Extreme values over definably complete ordered fields.  Only joint
definability and closedness of the ordinary sublevels on the given set are
needed for a minimum.  Neither a prior lower bound nor a choice of witnesses
definable in the level parameter is required.
-/

noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC.Extreme
open TarskiDC.Defs TarskiDC.Nested

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} {S : Set (Fin n → K)} {lo hi : Fin n → K} {f : (Fin n → K) → K}

def level (S : Set (Fin n → K)) (f : (Fin n → K) → K) (r : K) :
    Set (Fin n → K) := {x | x ∈ S ∧ f x ≤ r}

theorem level_def (ha : Agrees K) (hs : (Set.univ : Set K).Definable L S)
    (hf : (Set.univ : Set K).DefinableFun L f) : Family (level S f) := by
  apply conj (hs.preimage_comp (Sum.inr : Fin n → Fin 1 ⊕ Fin n))
  let F (v : Fin 1 ⊕ Fin n → K) : Fin 2 → K := ![f (v ∘ Sum.inr), v (.inl 0)]
  have hF : (Set.univ : Set K).DefinableMap L F := by
    intro i
    fin_cases i
    · exact hf.comp (g := fun v : Fin 1 ⊕ Fin n → K => v ∘ Sum.inr)
        (fun i => Set.DefinableFun.proj L (i := Sum.inr i))
    · exact Set.DefinableFun.proj L (i := Sum.inl 0)
  exact (le ha (var (0 : Fin 2)) (var (1 : Fin 2))).preimage_map hF

theorem lower_def (ha : Agrees K) (hd : Family (level S f)) :
    (Set.univ : Set K).Definable₁ L (lowerBounds (f '' S)) := by
  let p (b : Fin 1 → K) (v : Fin 1 ⊕ Fin n → K) :=
    v ∘ Sum.inr ∈ level S f (v (.inl 0)) → b 0 ≤ v (.inl 0)
  have h : D fun b => ∀ v, p b v := by
    apply allVec p
    apply impl
    · exact hd.preimage_comp (Sum.inr : Fin 1 ⊕ Fin n → Fin 1 ⊕ (Fin 1 ⊕ Fin n))
    · exact le ha (var (Sum.inl 0 : Fin 1 ⊕ (Fin 1 ⊕ Fin n)))
        (var (Sum.inr (Sum.inl 0)))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext b
  constructor
  · intro hb v hv
    exact (hb (Set.mem_image_of_mem f hv.1)).trans hv.2
  · rintro h _ ⟨x, hx, rfl⟩
    exact h (Sum.elim (fun _ => f x) x) ⟨hx, le_rfl⟩

def below (S : Set (Fin n → K)) (f : (Fin n → K) → K) (t : K) :
    Set (Fin n → K) := {x | ∃ r : Fin 1 → K, r 0 * t ≤ -1 ∧ x ∈ level S f (r 0)}

theorem below_def (ha : Agrees K) (hd : Family (level S f)) : Family (below S f) := by
  apply someVec (fun (v : Fin 1 ⊕ Fin n → K) (r : Fin 1 → K) =>
    r 0 * v (.inl 0) ≤ -1 ∧ v ∘ Sum.inr ∈ level S f (r 0))
  apply conj
  · exact le ha (mul ha (var (Sum.inr 0 : (Fin 1 ⊕ Fin n) ⊕ Fin 1))
      (var (Sum.inl (Sum.inl 0)))) (const (-1))
  · exact hd.preimage_comp (Sum.elim (Sum.inr : Fin 1 → (Fin 1 ⊕ Fin n) ⊕ Fin 1)
      (fun i => Sum.inl (Sum.inr i)))

omit [L.Structure K] in
theorem below_eq {t : K} (ht : 0 < t) : below S f t = level S f (-1 / t) := by
  ext x
  constructor
  · rintro ⟨r, hr, hx, h⟩
    exact ⟨hx, h.trans ((le_div_iff₀ ht).mpr hr)⟩
  · intro hx
    exact ⟨fun _ => -1 / t, (le_div_iff₀ ht).mp le_rfl, hx⟩

theorem shift_def (ha : Agrees K) (hd : Family (level S f)) (b : K) :
    Family (fun t => level S f (b + t)) := by
  let F (v : Fin 1 ⊕ Fin n → K) : Fin 1 ⊕ Fin n → K :=
    Sum.elim (fun _ => b + v (.inl 0)) (v ∘ Sum.inr)
  have hF : (Set.univ : Set K).DefinableMap L F := by
    rintro (i|i)
    · exact Set.TermDefinable.definable_tupleGraph _ _
        (add ha (const b) (var (Sum.inl 0 : Fin 1 ⊕ Fin n)))
    · exact Set.DefinableFun.proj L (i := Sum.inr i)
  exact hd.preimage_map hF

theorem neg_def (ha : Agrees K) (hf : (Set.univ : Set K).DefinableFun L f) :
    (Set.univ : Set K).DefinableFun L (fun x => -f x) := by
  have hneg : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => -v 0) :=
    Set.TermDefinable.definable_tupleGraph _ _ (neg ha (var 0))
  exact hneg.comp (g := fun x (_ : Fin 1) => f x) (fun _ => hf)

variable [TopologicalSpace K] [OrderTopology K] (ha : Agrees K) (dc : DC K)
    (hbox : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ hi i)

include ha dc hbox in
/-- If the values were unbounded below, the sublevels at −1/t would
be a nonempty nested family of closed sets with impossible intersection. -/
theorem bounded_below (hd : Family (level S f)) (hc : ∀ r, IsClosed (level S f r)) :
    BddBelow (f '' S) := by
  by_contra h
  have hne (t : K) (ht : 0 < t) : (below S f t).Nonempty := by
    rw [below_eq ht]
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := not_bddBelow_iff.mp h (-1 / t)
    exact ⟨x, hx, hlt.le⟩
  have hm (u t : K) (hu : 0 < u) (hut : u ≤ t) : below S f u ⊆ below S f t := by
    have ht := hu.trans_le hut
    rw [below_eq hu, below_eq ht]
    have hle : -1 / u ≤ -1 / t := by
      simpa only [neg_div, one_div] using neg_le_neg ((inv_le_inv₀ ht hu).mpr hut)
    exact fun _ hx => ⟨hx.1, hx.2.trans hle⟩
  obtain ⟨x, hx⟩ := intersection ha dc (below_def ha hd) hne hm
    (fun t ht y hy => hbox y ((below_eq ht) ▸ hy : y ∈ level S f (-1 / t)).1)
    (fun t ht => by rw [below_eq ht]; exact hc _)
  have hp : 0 < |f x| + 1 := by positivity
  have hp' := inv_pos.mpr hp
  have hz := hx _ hp'
  rw [below_eq hp'] at hz
  have bad := hz.2
  rw [div_inv_eq_mul, neg_one_mul] at bad
  linarith only [bad, neg_le_abs (f x)]

include ha dc hbox in
theorem minimum_sublevels (hne : S.Nonempty) (hd : Family (level S f))
    (hc : ∀ r, IsClosed (level S f r)) :
    ∃ a ∈ S, ∀ x ∈ S, f a ≤ f x := by
  obtain ⟨b, hb⟩ := definable_lub ha dc (lower_def ha hd)
    (bounded_below ha dc hbox hd hc) (hne.image f).bddAbove_lowerBounds
  have hg := isLUB_lowerBounds.mp hb
  have hex (t : K) (ht : 0 < t) : (level S f (b + t)).Nonempty := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, hlt⟩ := hg.exists_between (lt_add_of_pos_right b ht)
    exact ⟨x, hx, hlt.le⟩
  obtain ⟨a, h⟩ := intersection ha dc (shift_def ha hd b) hex
    (fun _ _ _ hut _ hx => ⟨hx.1, hx.2.trans (add_le_add_right hut b)⟩)
    (fun _ _ y hy => hbox y hy.1) (fun _ _ => hc _)
  refine ⟨a, (h 1 one_pos).1, fun x hx => le_trans ?_ (hg.1 (Set.mem_image_of_mem f hx))⟩
  by_contra! hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  linarith only [(h _ (sub_pos.mpr hbc)).2, hca]

include ha dc hbox in
theorem minimum (hne : S.Nonempty) (hs : (Set.univ : Set K).Definable L S)
    (hclosed : IsClosed S) (hf : (Set.univ : Set K).DefinableFun L f)
    (hcont : ContinuousOn f S) :
    ∃ a ∈ S, ∀ x ∈ S, f a ≤ f x :=
  minimum_sublevels ha dc hbox hne (level_def ha hs hf)
    (fun _ => hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic)

include ha dc hbox in
theorem maximum (hne : S.Nonempty) (hs : (Set.univ : Set K).Definable L S)
    (hclosed : IsClosed S) (hf : (Set.univ : Set K).DefinableFun L f)
    (hcont : ContinuousOn f S) :
    ∃ a ∈ S, ∀ x ∈ S, f x ≤ f a := by
  obtain ⟨a, hx, h⟩ := minimum ha dc hbox hne hs hclosed (neg_def ha hf) hcont.neg
  exact ⟨a, hx, fun y hy => neg_le_neg_iff.mp (h y hy)⟩

include ha dc hbox in
/-- Both bounds without requiring that S is inhabited. Applying the lower
bound argument to −f uses superlevels of f at 1/t. -/
theorem bounded (hs : (Set.univ : Set K).Definable L S) (hclosed : IsClosed S)
    (hf : (Set.univ : Set K).DefinableFun L f) (hcont : ContinuousOn f S) :
    BddBelow (f '' S) ∧ BddAbove (f '' S) := by
  refine ⟨bounded_below ha dc hbox (level_def ha hs hf)
    (fun _ => hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic), ?_⟩
  obtain ⟨b, hb⟩ := bounded_below ha dc hbox (level_def ha hs (neg_def ha hf))
    (fun _ => hcont.neg.preimage_isClosed_of_isClosed hclosed isClosed_Iic)
  refine ⟨-b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hbx : b ≤ -f x := hb (Set.mem_image_of_mem (fun y => -f y) hx)
  simpa only [neg_neg] using neg_le_neg hbx

end TarskiDC.Extreme

#print axioms TarskiDC.Extreme.bounded_below
#print axioms TarskiDC.Extreme.minimum_sublevels
#print axioms TarskiDC.Extreme.minimum
#print axioms TarskiDC.Extreme.maximum
#print axioms TarskiDC.Extreme.bounded
