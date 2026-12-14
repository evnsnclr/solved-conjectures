import IndependentLift

/-!
# Standard-part lifts of Khovanskii points

Specialize to the finite elements of any ordered field. For an independent
tuple, fixed-system existence and uniqueness (the relevant part of Berarducci–
Gallinaro, arXiv:2603.08365v3, Lemma 13.1) imply the system-independent version
of Lemma 13.3, without the change of generators in Lemma 13.2.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem ArchimedeanClass

variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

/-- The natural valuation ring as a rational algebra. -/
def boundedAlgebra (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] :
    Subalgebra ℚ K where
  carrier := {x | 0 ≤ mk x}
  add_mem' {x y} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) := (le_min hx hy).trans (min_le_mk_add x y)
  mul_mem' {x y} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) := add_nonneg hx hy
  algebraMap_mem' q := mk_ratCast_nonneg q

/-- Standard part on the natural valuation ring. -/
def residue (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] :
    boundedAlgebra K →ₐ[ℚ] ℝ where
  toFun x := stdPart x.val
  map_one' := stdPart_one
  map_mul' x y := stdPart_mul x.property y.property
  map_zero' := stdPart_zero
  map_add' x y := stdPart_add x.property y.property
  commutes' q := stdPart_ratCast q

/-- Every rational expression in the coordinates is a finite element. -/
def BoundedField {ι : Type} (z : ι → K) : Prop :=
  ∀ x ∈ IntermediateField.adjoin ℚ (Set.range z), 0 ≤ mk x

theorem BoundedField.coord {ι : Type} {z : ι → K} (h : BoundedField z) (i : ι) :
    0 ≤ mk (z i) :=
  h _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))

theorem stdPart_aeval {ι : Type} (z : ι → K) (hf : ∀ i, 0 ≤ mk (z i))
    (q : MvPolynomial ι ℚ) :
    stdPart (aeval z q) = aeval (stdPart ∘ z) q := by
  let w : ι → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
  have he : (aeval z q) = (boundedAlgebra K).val (aeval w q) :=
    (comp_aeval_apply w (boundedAlgebra K).val q).symm
  rw [he]
  exact comp_aeval_apply w (residue K) q

/-- Absence of nonzero infinitesimal polynomial values characterizes the
field-containment condition. -/
theorem boundedField_iff {ι : Type} (z : ι → K) (hf : ∀ i, 0 ≤ mk (z i)) :
    BoundedField z ↔ ∀ q : MvPolynomial ι ℚ, aeval (stdPart ∘ z) q = 0 → aeval z q = 0 := by
  constructor
  · intro h q hq
    rw [← stdPart_aeval z hf q] at hq
    have ha : aeval z q ∈ Algebra.adjoin ℚ (Set.range z) := by
      rw [← aeval_range]
      exact ⟨q,rfl⟩
    have hb : aeval z q ∈ IntermediateField.adjoin ℚ (Set.range z) :=
      IntermediateField.algebra_adjoin_le_adjoin _ _ ha
    by_contra hn
    have hm := stdPart_mul (h _ hb) (h _ (inv_mem hb))
    rw [mul_inv_cancel₀ hn, stdPart_one, hq, zero_mul] at hm
    exact one_ne_zero hm
  · intro h x hx
    have halg : Algebra.adjoin ℚ (Set.range z) ≤ boundedAlgebra K := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact hf i
    obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    by_cases hzero : b = 0
    · simp [hzero]
    have hstd : stdPart b ≠ 0 := by
      intro hh
      rw [← aeval_range] at hb
      obtain ⟨q,rfl⟩ := hb
      change stdPart (aeval z q) = 0 at hh
      rw [stdPart_aeval z hf] at hh
      exact hzero (h q hh)
    have hmk : mk b = 0 := not_not.mp (stdPart_eq_zero.not.mp hstd)
    rw [div_eq_mul_inv, mk_mul, mk_inv, hmk, neg_zero, add_zero]
    exact halg ha

/-- A lift of a particular regular system automatically generates a bounded field
when the exponential arguments are independent in the residue. -/
theorem boundedField_of_regular_lift (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → K)
    (hf : ∀ i, 0 ≤ mk (z i)) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (stdPart ∘ z)).det ≠ 0)
    (hexp : ∀ i, stdPart (z (.inr i)) = Real.exp (stdPart (z (.inl (g i)))))
    (hli : LinearIndependent ℚ (fun i ↦ stdPart (z (.inl (g i))))) :
    BoundedField z := by
  let w : Coordinates n l → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
  have he (q : MvPolynomial (Coordinates n l) ℚ) :
      (boundedAlgebra K).val (aeval w q) = aeval z q :=
    comp_aeval_apply w (boundedAlgebra K).val q
  have hw (k : Fin n) : aeval w (P k) = 0 :=
    Subtype.ext ((he (P k)).trans (hz k))
  rw [boundedField_iff z hf]
  intro q hq
  have h := (regular_lift_relations sc (residue K) g P w hw hreg hexp hli q).mp hq
  rw [← he, h, map_zero]

/-- The predicate G can impose the graph equations, with their domain restrictions.
A unique finite lift for this particular regular system then yields the unique
bounded-field lift satisfying G, with no reference to P in the conclusion. -/
theorem existsUnique_independent_lift (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (G : (Coordinates n l → K) → Prop)
    (hreg : (expJac g P a).det ≠ 0)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    (hli : LinearIndependent ℚ (fun i ↦ a (.inl (g i))))
    (hlift : ∃! z, G z ∧ stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧
      ∀ k, aeval z (P k) = 0) :
    ∃! z, G z ∧ stdPart ∘ z = a ∧ BoundedField z := by
  obtain ⟨z, ⟨hG, ha, hf, hz⟩, hu⟩ := hlift
  subst a
  refine ⟨z, ⟨hG, rfl, boundedField_of_regular_lift sc g P z hf hz hreg hexp hli⟩, ?_⟩
  rintro y ⟨hy, he, hb⟩
  refine hu y ⟨hy, he, hb.coord, fun k ↦ ?_⟩
  apply (boundedField_iff y hb.coord).mp hb
  rw [he, ← stdPart_aeval z hf, hz, stdPart_zero]

end TarskiLift
