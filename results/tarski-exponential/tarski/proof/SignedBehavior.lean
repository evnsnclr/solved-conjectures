import SignedCurve

/-! Crossing a restored transversal with positive orientation causes a
strict downward jump in the marked count. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology

variable {M K : Type} [Field M] [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n) (g : Poly M n)

def marked (b : K) := count (trunc f E P k b) k (marker (ev f E g) (ev f E (detPoly P)))

theorem behavior (ha : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0)
    (hpos : ∀ x ∈ curve f E P k, ev f E g x = 0 → 0 < ev f E (D P k g) x)
    {b q : K} (hfin : (fiber (trunc f E P k b) k q).Finite)
    (hint : ∀ x ∈ fiber (trunc f E P k b) k q, size x < b) :
    LocalDecrease (marked f P k g b) q ∧
    (∀ x ∈ fiber (trunc f E P k b) k q, ev f E g x = 0 → Jump (marked f P k g b) q) := by
  let V := fiber (trunc f E P k b) k q
  choose F dF using fun z : ↥V => chart_at f P k ha dc he hk z.property.1.1 z.property.2
    (hint _ z.property) (hr _ z.property.1.1)
  let W := marker (ev f E g) (ev f E (detPoly P))
  have h (z : ↥V) : Stable W q z.val (F z).path ∧ (ev f E g z.val = 0 → Falls W q z.val (F z).path) := by
    apply marker_behavior (ev_cont f E (exp_cont he) _) (ev_cont f E (exp_cont he) _) _
      (F z).through (F z).cont
    · intro hg
      rw [ev_detPoly]
      exact ⟨_,hpos _ z.property.1.1 hg,dF z g⟩
    · rw [ev_detPoly]
      exact hr _ z.property.1.1
  have hs := fun z => (h z).1
  have ht := trunc_data f P k ha he b
  refine ⟨local_decrease ha dc ht hfin (F := F) hs,?_⟩
  intro x hx hg
  exact local_jump ha dc ht hfin (F := F) hs ⟨x,hx⟩ ((h ⟨x,hx⟩).2 hg)

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.behavior
