import RadialCritical
import SignedSections

/-!
The induction hypothesis at smaller masks implies finiteness of
the radial critical locus and of each polynomial level avoiding it.
The regular systems witnessing this can vary with the point. Use
finite_of_up on the locus itself.
-/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial

variable {M K : Type} [Field M] [Field K] {n l : ℕ}

theorem map_radial (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n) :
    MvPolynomial.map f (radial P k) = radial (fun i => MvPolynomial.map f (P i)) k := by
  unfold radial D detPoly
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  have hv : MvPolynomial.map f (Function.update P k sizePoly i) =
      Function.update (fun i => MvPolynomial.map f (P i)) k sizePoly i := by
    by_cases h : i = k
    · simp [h, sizePoly, map_sum]
    · simp [h]
  change MvPolynomial.map f (gradPoly (Function.update P k sizePoly i) j) =
    gradPoly (Function.update (fun i => MvPolynomial.map f (P i)) k sizePoly i) j
  simp only [gradPoly, map_add, map_mul, map_X, ← pderiv_map, hv]

variable [L.Structure M] [L.Structure K] [LinearOrder M] [IsOrderedRing M]
    [LinearOrder K] [IsOrderedRing K] {f : M →+* K}

theorem bounded_by_lower (h : Pair f) {S : Set (Fin n → K)} (hs : S.Finite)
    (hd : ∀ y ∈ S, ∃ x, f ∘ x = y) :
    ∃ b : M, ∀ y ∈ S, size y ≤ f b := by
  obtain ⟨b,hb⟩ := ((hs.image size).preimage h.mono.injective.injOn).bddAbove
  refine ⟨b,fun y hy => ?_⟩
  obtain ⟨x,rfl⟩ := hd y hy
  have he : size (f ∘ x) = f (size x) := by simp [size, map_sum]
  rw [he]
  exact h.mono.monotone (hb (show size x ∈ f ⁻¹' (size '' S) from ⟨_,hy,he⟩))

variable (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    {P : Fin n → Poly M n} (hP : ∀ i, Clean s (P i)) {k : Fin n} (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0)

include h ih hs hP hk hr

theorem finite_radial :
    {x | x ∈ curve f E P k ∧ ev f E (radial P k) x = 0}.Finite := by
  apply finite_of_up h ih hs
  intro g o i a x hx
  let : TopologicalSpace (Up K) := Preorder.topology _
  let : OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j => (hx j).1)
  have he := (rep_ev_iff h a x (radial P k)).mpr (Eventually.of_forall fun j => (hx j).2)
  rw [map_radial] at he
  exact radial_regular _ _ _ a hp.dk hp.laws (fun i => map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) hx' he

theorem finite_off_critical_values {g : Poly M n} (hg : Clean s g)
    (havoid : ∀ y ∈ curve f E P k, ev f E g y = 0 → ev f E (radial P k) y ≠ 0) :
    {x | x ∈ curve f E P k ∧ ev f E g x = 0}.Finite := by
  apply finite_of_up h ih hs
  intro b o i a x hx
  let : TopologicalSpace (Up K) := Preorder.topology _
  let : OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j => (hx j).1)
  have he := (rep_ev_iff h a x g).mpr (Eventually.of_forall fun j => (hx j).2)
  refine regular_off_critical_values _ _ _ a hp.dk hp.laws (fun i => map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) (map_clean f s hg) ?_ hx' he
  intro y hy hz hc
  choose v hv using fun i => Quotient.exists_rep (y i)
  let u : ℕ → Fin n → K := fun j i => v i j
  have hu : repVec u = y := funext hv
  rw [← hu] at hy hz hc
  rw [← map_radial] at hc
  obtain ⟨j,hj,hz',hc'⟩ := (((rep_curve_iff h a u P k).mp hy).and
    (((rep_ev_iff h a u g).mp hz).and ((rep_ev_iff h a u (radial P k)).mp hc))).exists
  exact havoid _ hj hz' hc'

theorem radial_bounds {g : Poly M n} (hg : Clean s g) :
    ∃ (A : Set M) (b : M), A.Finite ∧
      (∀ y ∈ curve f E P k, ev f E (radial P k) y = 0 → size y ≤ f b) ∧
      ∀ r ∉ A, ∃ c : M, ∀ y ∈ curve f E P k, ev f E g y = f r → size y ≤ f c := by
  let : TopologicalSpace K := Preorder.topology _
  let : OrderTopology K := ⟨rfl⟩
  let S := {x | x ∈ curve f E P k ∧ ev f E (radial P k) x = 0}
  have hS : S.Finite := finite_radial h ih hs hP hk hr
  obtain ⟨b,hb⟩ := bounded_by_lower h hS fun y hy =>
    ih h s hs y (radial_regular f P k h.b h.dk h.laws hP hk hr hy.1 hy.2)
  let A := f ⁻¹' (ev f E g '' S)
  refine ⟨A, b, (hS.image _).preimage h.mono.injective.injOn,
    fun y hy he => hb y ⟨hy,he⟩, ?_⟩
  intro r hr'
  let p := g - C r
  have hp : Clean s p := by rw [Clean, show p = g - C r from rfl, map_sub, prune_C,
    show prune s g = g from hg]
  have he (y) : ev f E p y = 0 ↔ ev f E g y = f r := by simp [p, ev, sub_eq_zero]
  have havoid : ∀ y ∈ curve f E P k, ev f E p y = 0 → ev f E (radial P k) y ≠ 0 :=
    fun y hy hz hc => hr' ⟨y, ⟨hy,hc⟩, (he y).mp hz⟩
  have hfin := finite_off_critical_values h ih hs hP hk hr hp havoid
  obtain ⟨c,hc⟩ := bounded_by_lower h hfin fun y hy =>
    ih h s hs y (regular_off_critical_values f P k h.b h.dk h.laws hP hk hr hp havoid hy.1 hy.2)
  exact ⟨c,fun y hy hz => hc y ⟨hy,(he y).mpr hz⟩⟩

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.radial_bounds
