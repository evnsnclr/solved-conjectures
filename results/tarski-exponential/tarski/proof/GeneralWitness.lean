import GeneralRegular

/-!
Regular witnesses preserve every polynomial zero relation over M at the
original point, subject to an optional mask for the allowed exponential
slots. They are conditional on the scalar and implicit graph interfaces.
No increase in arity or cofinality assumption on M is used.
-/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift

variable {M N : Type} [Field M] [Field N] {n : ℕ} (f : M →+* N)

/-- A finite list of equations detects every allowed relation at a fixed point. -/
theorem finite_relations (d : N → N) (s : Fin n → Bool) (x : Fin n → N) :
    ∃ S : Finset (Poly M n), (∀ p ∈ S, Clean s p) ∧ (∀ p ∈ S, ev f d p x = 0) ∧
      ∀ y, (∀ p ∈ S, ev f d p y = 0) → ∀ p, Clean s p → ev f d p x = 0 → ev f d p y = 0 := by
  classical
  let I : Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id x)).comp (prune s))
  have hI (p : Poly M n) : p ∈ I ↔ ev f d (prune s p) x = 0 := Iff.rfl
  obtain ⟨m, q, hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let S := Finset.univ.image fun i => prune s (q i)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact prune_prune s _
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rw [← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro y hy p hc hp
    let J : Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id y)).comp (prune s))
    have hJ (p : Poly M n) : p ∈ J ↔ ev f d (prune s p) y = 0 := Iff.rfl
    have hIJ : I ≤ J := by
      rw [← hq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hJ _).mpr (hy _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    unfold Clean at hc
    rw [← hc] at hp ⊢
    exact (hJ p).mp (hIJ ((hI p).mpr hp))

variable [LinearOrder N] [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] (ha : Agrees N) (dc : DC N) (hd : Continuous (E : N → N))
    (R : ScalarRules N) (implG : ImplicitLaw f E)
include ha dc hd R implG

/-- Every allowed vanishing relation is preserved simultaneously. Inactive
slots use no additional exponential equations over the coefficient field. -/
theorem masked_witness (s : Fin n → Bool) (x : Fin n → N) :
    ∃ (a : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, Clean s (P i)) ∧ (∀ i, ev f E (P i) a = 0) ∧ (jac f E P a).det ≠ 0 ∧
      ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 := by
  have aux (T : Finset (Fin n)) :
      ∃ (a : Fin n → N) (P : Fin n → Poly M n),
        (∀ i, Clean s (P i)) ∧ (∀ i ∈ T, ev f E (P i) a = 0) ∧
        (∀ i ∉ T, P i = X (.inl i)) ∧ (jac f E P a).det ≠ 0 ∧
        ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨x,fun i => X (.inl i),fun i => prune_X s i,by simp,fun _ _ => rfl,?_,
        fun _ _ h => h⟩
      rw [jac_coord, Matrix.det_one]
      exact one_ne_zero
    | @insert k T hk ih =>
      obtain ⟨y,P,hP,hT,hX,hreg,hkeep⟩ := ih
      obtain ⟨S,hS,hy,hrep⟩ := finite_relations f E s y
      obtain ⟨a,hga,p,hcl,hp,hreg'⟩ := next_row f ha dc hd R implG s S P k y hS hP
        (hX k hk) ⟨hy,hreg⟩
      have he := hrep a hga.1
      refine ⟨a,Function.update P k p,clean_update s hP k hcl,?_,?_,hreg',
        fun q hq h => he q hq (hkeep q hq h)⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · rw [Function.update_self]
          exact hp
        · rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ h))]
          exact he _ (hP i) (hT i h)
      · intro i hi
        have h := not_or.mp (mt Finset.mem_insert.mpr hi)
        rw [Function.update_of_ne h.1, hX i h.2]
  obtain ⟨a,P,hP,hT,_,hreg,hkeep⟩ := aux Finset.univ
  exact ⟨a,P,hP,fun i => hT i (Finset.mem_univ i),hreg,hkeep⟩

theorem full_witness (x : Fin n → N) :
    ∃ (a : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, ev f E (P i) a = 0) ∧ (jac f E P a).det ≠ 0 ∧
      ∀ p, ev f E p x = 0 → ev f E p a = 0 := by
  obtain ⟨a,P,_,hP,hreg,hkeep⟩ := masked_witness f ha dc hd R implG (fun _ => true) x
  exact ⟨a,P,hP,hreg,fun p => hkeep p (clean_all p)⟩

end TarskiDC.Reg
#print axioms TarskiDC.Reg.masked_witness
#print axioms TarskiDC.Reg.full_witness
