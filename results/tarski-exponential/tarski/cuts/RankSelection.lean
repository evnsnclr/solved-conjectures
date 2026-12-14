import RankDifferentials
import RankCoeffs

/-!
Regularity supplies an upper bound on transcendence degree witnessed
by a selected subfamily of active input slots. The generated field includes
all ordinary coordinates and only the exponential coordinates in the mask.
-/
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg TarskiLift MvPolynomial

def generated (M : Type) [Field M] {N : Type} [Field N] [Algebra M N] {n : ℕ}
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) : IntermediateField M N :=
  IntermediateField.adjoin M (Set.range (masked s e x))

variable {M N : Type} [Field M] [Field N] [Algebra M N] {n : ℕ}

theorem finite_generated (M : Type) [Field M] [Algebra M N]
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) :
    Algebra.EssFiniteType M (generated M s e x) :=
  IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range (masked s e x)))

theorem mem_generated (M : Type) [Field M] [Algebra M N]
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) (i : Fin n) :
    x i ∈ generated M s e x :=
  IntermediateField.subset_adjoin M (Set.range (masked s e x))
    (Set.mem_range_self (Sum.inl i : Coordinates n n))

theorem exp_mem_generated (M : Type) [Field M] [Algebra M N]
    (s : Fin n → Bool) (e : N → N) (x : Fin n → N) (i : Fin n) (hi : s i = true) :
    e (x i) ∈ generated M s e x := by
  have h : masked s e x (.inr i) ∈ generated M s e x :=
    IntermediateField.subset_adjoin M (Set.range (masked s e x))
      (Set.mem_range_self (Sum.inr i : Coordinates n n))
  simpa only [masked, Sum.elim_inr, hi, if_true] using h

variable [CharZero M] [LinearOrder N] [IsOrderedRing N] {e : N → N}

theorem regular_selection (he : ExpLaws e) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = e (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) e (P i) x = 0)
    (hreg : (jac (algebraMap M N) e P x).det ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → Fin n),
      (∀ i, s (b i) = true) ∧
      (∀ (c : ι → ℤ) (r : M), lin (x ∘ b) c = algebraMap M N r → ∀ i, c i = 0) ∧
      Algebra.trdeg M (generated M s e x) ≤ Fintype.card ι := by
  classical
  let K := generated M s e x
  let z := masked s e x
  let w : Coordinates n n → K := fun i => ⟨z i, IntermediateField.subset_adjoin M _
    (Set.mem_range_self i)⟩
  have hw (p : Poly M n) (h : Clean s p) :
      K.val (aeval w p) = ev (algebraMap M N) e p x := by
    rw [comp_aeval_apply]
    change aeval (masked s e x) p = _
    rw [masked_eval, show prune s p = p from h]
  have hwz (i : Fin n) : aeval w (P i) = 0 := by
    apply K.val.injective
    change K.val (aeval w (P i)) = K.val 0
    rw [hw _ (hc i), hz, map_zero]
  have hwr : aeval w (detPoly P) ≠ 0 := by
    intro h
    apply hreg
    rw [← ev_detPoly, ← hw _ (clean_det s hc), h, map_zero]
  have hwgen : IntermediateField.adjoin M (Set.range w) = ⊤ := by
    apply top_unique
    rintro ⟨a, ha⟩ hmem
    clear hmem
    change a ∈ IntermediateField.adjoin M (Set.range z) at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r => exact IntermediateField.algebraMap_mem _ r
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | mul a b _ _ iha ihb => exact mul_mem iha ihb
    | inv a _ ih => exact inv_mem ih
  let : Algebra.EssFiniteType M K := finite_generated M s e x
  let D := KaehlerDifferential.D M K
  let v (i : Fin n) := D (w (.inr i)) - w (.inr i) • D (w (.inl i))
  obtain ⟨ι, b, hb, hspan, hli⟩ := exists_linearIndependent' K v
  let : Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let a (i : ι) := w (.inl (b i))
  let y (i : ι) := w (.inr (b i))
  have hy (i) : y i ≠ 0 := by
    intro h
    apply hli.ne_zero i
    change D (y i) - y i • D (a i) = 0
    rw [h, map_zero, zero_smul, sub_zero]
  have hs (i) : s (b i) = true := by
    by_contra h
    apply hy i
    apply K.val.injective
    rw [map_zero]
    change masked s e x (.inr (b i)) = 0
    simp [masked, h]
  have hyval (i) : K.val (y i) = e ((x ∘ b) i) := by
    change masked s e x (.inr (b i)) = _
    simp [masked, hs]
  refine ⟨ι, inferInstance, b, hs, ?_, ?_⟩
  · intro c r hr
    apply independent_mod_base D a y hy hli c r (e₀ r)
    · apply K.val.injective
      change K.val (∑ i, c i • a i) = K.val (algebraMap M K r)
      rw [map_sum, K.val.commutes]
      simp only [map_zsmul]
      exact hr
    · apply K.val.injective
      change K.val (∏ i, y i ^ c i) = K.val (algebraMap M K (e₀ r))
      rw [map_prod, K.val.commutes]
      simp only [map_zpow₀, hyval]
      rw [← exp_lin he, hr, he₀]
  · change Algebra.trdeg M K ≤ _
    rw [← Support.DifferentialDimension.kaehler_rank_eq_trdeg M K, ← rank_top K Ω[K⁄M],
      ← span_defects P w hwz hwr hwgen, ← hspan]
    exact (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype ι))

end TarskiDC.Rank

#print axioms TarskiDC.Rank.regular_selection
