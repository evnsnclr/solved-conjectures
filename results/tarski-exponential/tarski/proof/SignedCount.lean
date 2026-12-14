import SignedCut

/-! Count a finite fiber with weights 0,1,2 by tagging points with two
possible Boolean tags. Thresholds are definable with no uniform cardinal
bound, via existential witnesses for k distinct tagged points. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M K : Type} {n : ℕ}

def fiber (C : Set (Fin n → K)) (p : Fin n) (t : K) : Set (Fin n → K) :=
  {x | x ∈ C ∧ x p = t}

def sites (C : Set (Fin n → K)) (p : Fin n) (W : Bool → Set (Fin n → K)) (t : K) :
    Set ((Fin n → K) × Bool) := {z | z.1 ∈ fiber C p t ∧ z.1 ∈ W z.2}

def count (C : Set (Fin n → K)) (p : Fin n) (W : Bool → Set (Fin n → K)) (t : K) :=
  (sites C p W t).ncard

variable {C : Set (Fin n → K)} {p : Fin n} {W : Bool → Set (Fin n → K)}

theorem sites_finite {t : K} (h : (fiber C p t).Finite) :
    (sites C p W t).Finite :=
  (h.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset fun _ hz => ⟨hz.1, trivial⟩

theorem count_eq (f : M → K) (hf : Function.Injective f)
    {D : Set (Fin n → M)} {V : Bool → Set (Fin n → M)}
    (hC : ∀ x, x ∈ D ↔ f ∘ x ∈ C) (hW : ∀ b x, x ∈ V b ↔ f ∘ x ∈ W b)
    (t : M) (hback : ∀ x ∈ fiber C p (f t), ∃ y, f ∘ y = x) :
    count D p V t = count C p W (f t) := by
  refine Set.ncard_congr (fun z _ => (f ∘ z.1, z.2)) ?_ ?_ ?_
  · rintro ⟨x,b⟩ ⟨⟨hx,hp⟩,hw⟩
    exact ⟨⟨(hC _).mp hx,congrArg f hp⟩,(hW _ _).mp hw⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ _ _ h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (funext fun i => hf (congrFun he i)) rfl
  · rintro ⟨x,b⟩ ⟨hx,hw⟩
    obtain ⟨y,rfl⟩ := hback x hx
    exact ⟨(y,b),⟨⟨(hC _).mpr hx.1,hf hx.2⟩,(hW _ _).mpr hw⟩,rfl⟩

theorem count_iff (t : K) (k : ℕ) (h : (fiber C p t).Finite) :
    k ≤ count C p W t ↔
      ∃ (b : Fin k → Bool) (v : Fin k × Fin n → K),
        (∀ i, ((fun j => v (i,j)), b i) ∈ sites C p W t) ∧
        Function.Injective (fun i => ((fun j => v (i,j)), b i)) := by
  classical
  letI := (sites_finite (W := W) h).fintype
  change k ≤ (sites C p W t).ncard ↔ _
  have hcard : k ≤ (sites C p W t).ncard ↔ Nonempty (Fin k ↪ ↥(sites C p W t)) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Set.fintypeCard_eq_ncard]
  rw [hcard]
  constructor
  · rintro ⟨e⟩
    exact ⟨fun i => (e i).val.2, fun z => (e z.1).val.1 z.2, fun i => (e i).property,
      fun i j hij => e.injective (Subtype.ext hij)⟩
  · rintro ⟨b,v,hv,hi⟩
    exact ⟨⟨fun i => ⟨_,hv i⟩,fun i j hij => hi (congrArg Subtype.val hij)⟩⟩

variable [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {α β : Type}

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem const_prop (P : Prop) : Defs.D fun _ : α → K => P := by
  by_cases h : P
  · simpa [Defs.D,h] using (Set.definable_univ (A := Set.univ) (L := L) (M := K) (α := α))
  · simpa [Defs.D,h] using (Set.definable_empty (A := Set.univ) (L := L) (M := K) (α := α))

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem exists_idx [Finite β] {P : (α → K) → β → Prop} (h : ∀ i, Defs.D fun v => P v i) :
    Defs.D fun v => ∃ i, P v i := by
  simp only [Defs.D, Set.ofPred_exists]
  exact Set.definable_iUnion_of_finite h

theorem inj_def (a : Agrees K) {k : ℕ} (b : Fin k → Bool) (u : Fin k × Fin n → α) :
    Defs.D fun v : α → K => Function.Injective (fun i => ((fun j => v (u (i,j))), b i)) := by
  change Defs.D fun v : α → K => ∀ i j, ((fun l => v (u (i,l))),b i) =
    ((fun l => v (u (j,l))),b j) → i = j
  apply Defs.allIdx
  intro i
  apply Defs.allIdx
  intro j
  apply Defs.impl _ (const_prop (i = j))
  simp only [Prod.mk.injEq, funext_iff]
  apply Defs.conj _ (const_prop (b i = b j))
  exact Defs.allIdx fun l => defeq_term a (Defs.var _) (Defs.var _)

theorem count_def (a : Agrees K) (hC : (Set.univ : Set K).Definable L C)
    (hW : ∀ b, (Set.univ : Set K).Definable L (W b)) (hfin : ∀ t, (fiber C p t).Finite) :
    CountDef K (count C p W) := by
  intro k
  unfold Set.Definable₁
  simp only [Set.mem_ofPred_eq, count_iff _ _ (hfin _)]
  apply exists_idx
  intro b
  apply Defs.someVec (fun (v : Fin 1 → K) (w : Fin k × Fin n → K) =>
    (∀ i, ((fun j => w (i,j)), b i) ∈ sites C p W (v 0)) ∧
      Function.Injective (fun i => ((fun j => w (i,j)), b i)))
  apply Defs.conj _ (inj_def a b Sum.inr)
  apply Defs.allIdx
  intro i
  let u := fun j => (Sum.inr (i,j) : Fin 1 ⊕ Fin k × Fin n)
  exact Defs.conj (Defs.conj (hC.preimage_comp u)
      (defeq_term a (Defs.var (u p)) (Defs.var (Sum.inl 0))))
    ((hW (b i)).preimage_comp u)

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.count_def
#print axioms TarskiDC.Reg.Signed.count_eq
