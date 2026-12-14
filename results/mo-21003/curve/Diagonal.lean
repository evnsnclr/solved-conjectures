import Taylor
import Delta
import Character

/-!
# Excluding the diagonal character

A quotient of the tensor product surjects onto a jet algebra one dimension
smaller. Multiplication on the kernel line gives a character. If it were
the original inclusion on R, Taylor expansion to the next order would
give the same lift of R as the quotient map. The last row of the equation
then forces the quotient itself to be an image of the shorter jet algebra.
-/

open scoped TensorProduct IntermediateField
namespace MO21003

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero K]
  (D : Derivation k K K) (R : Subalgebra k K)
  {A : Type*} [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
  {s : ℕ}

private theorem diagonal_lifts (x : R) (hx : D (x : K) = 1)
    (halg : Algebra.IsAlgebraic k⟮(x : K)⟯ K) (hs : 0 < s)
    (ψ : R →ₐ[k] A) (q : A →ₐ[K] Jet K s)
    (hq : ∀ y : R, q (ψ y) = taylorAt D _ (jetX_pow K s) (y : K))
    (φ : A →ₐ[K] K) (hφ : ∀ y : R, φ (ψ y) = (y : K))
    (hact : ∀ a i : A, q i = 0 → a * i = (φ a) • i) :
    ∃ (t : A) (ht : t^(s+1) = 0), ψ = (taylorAt D t ht).comp R.val := by
  let t := ψ x - algebraMap K A (x : K)
  have hqt : q t = jetX K s := by
    unfold t
    rw [map_sub, hq, taylorAt_parameter D _ _ _ hx, q.commutes, add_sub_cancel_left]
  have hφt : φ t = 0 := by
    unfold t
    rw [map_sub, hφ, φ.commutes]
    exact sub_self _
  have hnil : t^(s+1) = 0 := by
    rw [pow_succ', hact t _ (by rw [map_pow, hqt, jetX_pow]), hφt, zero_smul]
  let χ := (taylorAt D t hnil).comp R.val
  have he : ψ x = χ x := by
    change ψ x = taylorAt D t hnil (x : K)
    rw [taylorAt_parameter D _ _ _ hx]
    exact (add_sub_cancel _ _).symm
  have hker (y : R) : q (ψ y - χ y) = 0 := by
    rw [map_sub, hq, sub_eq_zero]
    have h := taylorAt_map D q t hnil (Nat.le_succ s)
      (show (q t)^s = 0 by rw [hqt, jetX_pow]) (y : K)
    change taylorAt D _ (jetX_pow K s) (y : K) = q (taylorAt D t hnil (y : K))
    simpa only [taylorAt_apply, hqt] using h.symm
  have hχ (y : R) : φ (χ y) = (y : K) := by
    have h := taylorAt_map D φ t hnil (Nat.le_succ s)
      (show (φ t)^s = 0 by rw [hφt, zero_pow hs.ne']) (y : K)
    have h0 := taylorAt_zero (A := K) D hs (y : K)
    change φ (taylorAt D t hnil (y : K)) = (y : K)
    rw [h]
    simpa only [taylorAt_apply, hφt, Algebra.algebraMap_self, RingHom.id_apply] using h0
  refine ⟨t,hnil,equal_lifts_of_leibniz R x halg ψ χ he ?_⟩
  intro u v
  calc
    ψ (u*v) - χ (u*v) = ψ u * (ψ v - χ v) + χ v * (ψ u - χ u) := by
      rw [map_mul, map_mul]
      ring
    _ = _ := by rw [hact _ _ (hker v), hact _ _ (hker u), hφ, hχ]

private theorem jet_dimension_bound (p : K ⊗[k] R →ₐ[K] A) (hp : Function.Surjective p)
    (t : A) (ht : t^(s+1) = 0) (ht' : t^s = 0)
    (hpχ : ∀ b : K, ∀ y : R, p (b ⊗ₜ[k] y) = b • taylorAt D t ht (y : K)) :
    Module.finrank K A ≤ s := by
  have he : (jetEval t ht').comp (taylorJet D R s) = p := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro y
    change jetEval t ht' (taylorJet D R s (1 ⊗ₜ[k] y)) = p (1 ⊗ₜ[k] y)
    rw [jetEval_taylorJet, hpχ, taylorAt_apply, taylorAt_apply, Finset.sum_range_succ,
      ht', mul_zero, add_zero]
  have hsurj : Function.Surjective (jetEval (K := K) t ht') := by
    intro b
    obtain ⟨w,rfl⟩ := hp b
    exact ⟨taylorJet D R s w, AlgHom.congr_fun he w⟩
  have := jet_finite K s
  exact (LinearMap.finrank_le_finrank_of_surjective
    (f := (jetEval (K := K) t ht').toLinearMap) hsurj).trans_eq (jet_finrank K s)

variable {ι : Type*} [Fintype ι]

private theorem residual_point_of_maps (x : R) (hx : D (x : K) = 1)
    (halg : Algebra.IsAlgebraic k⟮(x : K)⟯ K) (a : ι → K) (z : ι → R)
    (hs : 0 < s) (hrow : ∀ j : ℕ, j < s → ∑ i, a i * D^[j] (z i : K) = 0)
    (hlast : ∑ i, a i * D^[s] (z i : K) = (s.factorial : K))
    (p : K ⊗[k] R →ₐ[K] A) (hp : Function.Surjective p)
    (hpF : p (∑ i, a i ⊗ₜ[k] z i) = 0)
    (q : A →ₐ[K] Jet K s) (hqp : q.comp p = taylorJet D R s)
    (hd : Module.finrank K A = s+1) :
    ∃ θ : R →ₐ[k] K, ∑ i, a i * θ (z i) = 0 ∧ θ ≠ R.val := by
  let ψ : R →ₐ[k] A := (AlgHom.liftEquiv k K R A).symm p
  have hpψ (b : K) (y : R) : p (b ⊗ₜ[k] y) = b • ψ y := by
    rw [← AlgHom.liftEquiv_tmul ψ, show (AlgHom.liftEquiv k K R A) ψ = p from
      (AlgHom.liftEquiv k K R A).apply_symm_apply p]
  have hq (y : R) : q (ψ y) = taylorAt D _ (jetX_pow K s) (y : K) := by
    have h := AlgHom.congr_fun hqp (1 ⊗ₜ[k] y)
    rwa [AlgHom.comp_apply, hpψ, one_smul, taylorJet_tmul, one_smul] at h
  have hsurj : Function.Surjective q := by
    intro u
    obtain ⟨w,rfl⟩ := taylorJet_surjective D R s x hx u
    exact ⟨p w, AlgHom.congr_fun hqp w⟩
  have : FiniteDimensional K A := Module.finite_of_finrank_pos (by rw [hd]; omega)
  obtain ⟨φ,hact⟩ := residual_character q hsurj (by rw [hd, jet_finrank])
  let θ := (φ.restrictScalars k).comp ψ
  have heq : ∑ i, a i • ψ (z i) = 0 := by
    simpa only [map_sum, hpψ] using hpF
  refine ⟨θ, ?_, ?_⟩
  · have h := congrArg φ heq
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    exact h
  · intro hθ
    have hφ (y : R) : φ (ψ y) = (y : K) := AlgHom.congr_fun hθ y
    obtain ⟨t,ht,hχ⟩ := diagonal_lifts D R x hx halg hs ψ q hq φ hφ hact
    have hpow : t^s = 0 := by
      rw [← taylorAt_last D a (fun i => (z i : K)) hrow hlast t ht]
      simpa only [hχ, AlgHom.comp_apply, Algebra.smul_def] using! heq
    have hle := jet_dimension_bound D R p hp t ht hpow (fun b y => by rw [hpψ,hχ]; rfl)
    omega

set_option maxHeartbeats 800000 in
/-- From the exact quotient dimension and the Wronskian equations, obtain
a character of R different from its original inclusion into K. -/
theorem residual_point (x : R) (hx : D (x : K) = 1)
    (halg : Algebra.IsAlgebraic k⟮(x : K)⟯ K) (a : ι → K) (z : ι → R)
    (hs : 0 < s) (hrow : ∀ j : ℕ, j < s → ∑ i, a i * D^[j] (z i : K) = 0)
    (hlast : ∑ i, a i * D^[s] (z i : K) = (s.factorial : K))
    (hd : Module.finrank K ((K ⊗[k] R) ⧸ Ideal.span {∑ i, a i ⊗ₜ[k] z i}) = s+1) :
    ∃ θ : R →ₐ[k] K, ∑ i, a i * θ (z i) = 0 ∧ θ ≠ R.val := by
  let I : Ideal (K ⊗[k] R) := Ideal.span {∑ i, a i ⊗ₜ[k] z i}
  have hI : ∀ u ∈ I, taylorJet D R s u = 0 := by
    intro u hu
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hu
    rw [map_mul, taylorJet_zero D R a z hrow, zero_mul]
  refine residual_point_of_maps (A := (K ⊗[k] R) ⧸ I)
    D R x hx halg a z hs hrow hlast (Ideal.Quotient.mkₐ K I)
    (Ideal.Quotient.mkₐ_surjective K I) ?_
    (Ideal.Quotient.liftₐ I (taylorJet D R s) hI) rfl ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  · exact hd

end MO21003

#print axioms MO21003.residual_point
