import SignedLevel
import BoxTransfer

/-! Model pairs for descending regular roots. The lower model is a DC
ordered exponential field with a copy of the reals, and the upper
model is elementarily equivalent to the real exponential field. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology

def slots {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]

structure Pair (f : M →+* K) : Prop where
  a : Agrees M
  b : Agrees K
  hm : Above dcTheory ℝ M
  hn : K ≅[L] ℝ
  mono : StrictMono f
  exp : ∀ x, f (E x) = E (f x)

def Below (l : ℕ) : Prop :=
  ∀ {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K}, Pair f → ∀ {n : ℕ} (s : Fin n → Bool), slots s < l → Descends f E s

def BoundedAt (l : ℕ) : Prop :=
  ∀ {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K}, Pair f → ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → K),
      slots s ≤ l → RegularOn f E s x → ∀ i, ∃ b : M, |x i| ≤ f b

variable {f : M →+* K}

theorem Pair.model (h : Pair f) : K ⊨ dcTheory :=
  (Theory.model_iff _).mpr fun φ hφ =>
    (h.hn.realize_sentence φ).mpr ((Theory.model_iff _).mp dc_model_real φ hφ)

theorem Pair.above (h : Pair f) : Above dcTheory ℝ K := by
  obtain ⟨e⟩ := h.hm.2
  obtain ⟨g,_,hg,hE⟩ := to_ring real_agrees h.a e
  refine ⟨h.model,full_embedding h.b (f := f ∘ g) ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro z _ rfl; simp
  · rintro z _ rfl; simp
  · rintro x _ y _ z _ rfl; simp
  · rintro x _ z _ rfl; simp
  · rintro x _ y _ z _ rfl; simp
  · exact fun _ _ _ _ => (h.mono.comp hg).le_iff_le.symm
  · rintro x _ z _ rfl
    change f (g (E x)) = _
    rw [hE,h.exp]; rfl

theorem Pair.dm (h : Pair f) : DC M := ((dc_model_iff M).mp h.hm.1).2

theorem Pair.dk (h : Pair f) : DC K := ((dc_model_iff K).mp h.model).2

theorem Pair.laws (h : Pair f) : ExpLaws (E : K → K) :=
  exp_laws h.b ((base_iff K).mp (Theory.model_union_iff.mp h.model).1).1

theorem Pair.up (h : Pair f) : Up K ⊨ dcTheory :=
  (Theory.model_iff _).mpr fun φ hφ =>
    (up_sent K φ).mpr ((Theory.model_iff _).mp h.model φ hφ)

variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]

theorem rep_exp (u : ℕ → K) : E (rep u) = rep (fun i => E (u i)) := by
  have h := Ultraproduct.funMap_cast (M := fun _ : ℕ => K) (u := U) fExp ![u]
  have hl : (fun j => rep ((![u] : Fin 1 → ℕ → K) j)) = ![rep u] := by
    funext j; fin_cases j; rfl
  have hr (i : ℕ) : (fun j => (![u] : Fin 1 → ℕ → K) j i) = ![u i] := by
    funext j; fin_cases j; rfl
  unfold E
  rw [← hl]
  exact h.trans (congrArg rep (funext fun i => congrArg _ (hr i)))

theorem Pair.diag (h : Pair f) (a : Agrees (Up K)) : Pair (diagonal h.b a) := by
  refine ⟨h.b,a,h.above,elementarilyEquivalent_iff.mpr
    (fun φ => (up_sent K φ).trans (h.hn.realize_sentence φ)),?_,?_⟩
  · intro x y hxy
    have hle : ∀ x y : K, diagonal h.b a x ≤ diagonal h.b a y ↔ x ≤ y := by
      intro x y
      rw [← a.le,← h.b.le]
      exact (up_le (fun _ => x) (fun _ => y)).trans Filter.eventually_const
    exact lt_of_le_not_ge ((hle _ _).mpr hxy.le) fun hy => hxy.not_ge ((hle _ _).mp hy)
  · intro x
    exact (rep_exp (fun _ => x)).symm

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.Pair.diag
