import SignedFinite

/-! Pointwise finiteness of all sphere sections of a lower-complexity
curve. Compactness regularizes the fresh point in the ultrapower. The
particular square system may depend on that point. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n l : ℕ}

def repVec (x : ℕ → Fin n → K) : Fin n → Up K := fun i => rep (fun j => x j i)

theorem finite_of_up (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    (S : Set (Fin n → K))
    (hr : ∀ [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
      (a : Agrees (Up K)) (x : ℕ → Fin n → K), (∀ j, x j ∈ S) →
       RegularOn (diagonal h.b a) E s (repVec x)) :
    S.Finite := by
  by_contra hn
  have : Infinite ↥S := Set.infinite_coe_iff.mpr hn
  let X := Infinite.natEmbedding ↥S
  let x := fun j => (X j).val
  have hi : Function.Injective x := fun _ _ h => X.injective (Subtype.ext h)
  obtain ⟨g,p,j,a,_⟩ := field_exists (Theory.model_union_iff.mp h.up).1
  exact no_fresh h.b a x hi (ih (h.diag a) s hs _ (hr a x (fun j => (X j).property)))

section
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
    (h : Pair f) (a : Agrees (Up K))

theorem rep_ev_map (x : ℕ → Fin n → K) (p : Poly M n) :
    ev (diagonal h.b a) E (MvPolynomial.map f p) (repVec x) =
      rep (fun j => ev f E p (x j)) := by
  unfold repVec; rw [rep_eval]
  simp_rw [ev_map]

theorem rep_ev_iff (x : ℕ → Fin n → K) (p : Poly M n) :
    ev (diagonal h.b a) E (MvPolynomial.map f p) (repVec x) = 0 ↔
      ∀ᶠ j in U.toFilter, ev f E p (x j) = 0 := by
  rw [rep_ev_map h a, ← map_zero (diagonal h.b a)]
  exact rep_iff _ _

theorem rep_curve_iff (x : ℕ → Fin n → K) (P : Fin n → Poly M n) (k : Fin n) :
    repVec x ∈ curve (diagonal h.b a) E (fun i => MvPolynomial.map f (P i)) k ↔
      ∀ᶠ j in U.toFilter, x j ∈ curve f E P k := by
  constructor
  · intro hy
    apply eventually_all.mpr
    intro i
    by_cases hi : i = k
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    exact ((rep_ev_iff h a x (P i)).mp (hy i hi)).mono fun _ he _ => he
  · intro hy i hi
    exact (rep_ev_iff h a x (P i)).mpr (hy.mono fun _ hx => hx i hi)

theorem rep_regular {P : Fin n → Poly M n} {k : Fin n}
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0) :
    ∀ z ∈ curve (diagonal h.b a) E (fun i => MvPolynomial.map f (P i)) k,
      (jac (diagonal h.b a) E (fun i => MvPolynomial.map f (P i)) z).det ≠ 0 := by
  intro z hz hn
  choose y hy using fun i => Quotient.exists_rep (z i)
  let x : ℕ → Fin n → K := fun j i => y i j
  have heq : repVec x = z := funext hy
  rw [← heq] at hz hn
  have hc := (rep_curve_iff h a x P k).mp hz
  unfold repVec at hn; rw [← ev_detPoly,rep_eval,← map_zero (diagonal h.b a)] at hn
  obtain ⟨j,hj,hj'⟩ := (hc.and ((rep_iff _ _).mp hn)).exists
  rw [ev_detPoly,jac_map] at hj'
  exact hr _ hj hj'

end

theorem finite_level (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    {P : Fin n → Poly M n} (hP : ∀ i, Clean s (P i)) {k : Fin n} (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0) (t : K) :
    {x | x ∈ curve f E P k ∧ size x = t}.Finite := by
  apply finite_of_up h ih hs
  intro g o i a x hx
  let : TopologicalSpace (Up K) := Preorder.topology _
  let : OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j => (hx j).1)
  have hlev : size (repVec x) = diagonal h.b a t := by
    unfold repVec; rw [← ev_size (diagonal h.b a) E,rep_eval]
    simp_rw [ev_size]
    exact (rep_iff _ _).mpr (Eventually.of_forall fun j => (hx j).2)
  exact level_regular _ _ _ a hp.dk hp.laws (fun i => map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) hx' hlev

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.finite_level
