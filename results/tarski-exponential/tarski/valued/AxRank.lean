import Ax
import AxKaehler
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The differential Ax inequality with distinguished extra coordinates.
In the valuation application the two separation properties below will follow
from finite, approximate Euler derivations. They need not satisfy an exact
exponential law.
-/

namespace TarskiAx
open KaehlerDifferential

variable {ι τ C K : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K]

/-- It suffices to test identities on unrestricted derivations. -/
theorem trdeg_of_separate
    (x y : ι → K) (t : τ → K)
    (hy : ∀ i, y i ≠ 0)
    (hlin : ∀ m : ι → ℤ, (∃ c : C, ∑ i, (m i : K) * x i = algebraMap C K c) → m = 0)
    (hconst : ∀ (z : K) (c : ι → K),
      (∀ d : Derivation C K K, d z = ∑ i, c i * ((y i)⁻¹ * d (y i) - d (x i))) →
      ∃ a : C, algebraMap C K a = z)
    (hsep : ∀ (g : τ → K) (c : ι → K),
      (∀ d : Derivation C K K, ∑ j, g j * d (t j) =
        ∑ i, c i * ((y i)⁻¹ * d (y i) - d (x i))) → ∀ j, g j = 0) :
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K := by
  let ω := fun i => (y i)⁻¹ • D C K (y i) - D C K (x i)
  let S := Submodule.span K (Set.range ω)
  let J := {f : Ω[K⁄C] →ₗ[K] K // ∀ i, f (ω i) = 0}
  let e : J → Derivation C K K := fun f => linearMapEquivDerivation C K f.val
  have he (f : J) (i : ι) : e f (y i) = y i * e f (x i) := by
    change f.val (D C K (y i)) = y i * f.val (D C K (x i))
    have h := f.property i
    simp only [ω, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    rw [← h, mul_inv_cancel_left₀ (hy i)]
  have hc (z : K) (hz : ∀ f, e f z = 0) : ∃ a : C, algebraMap C K a = z := by
    have hm : D C K z ∈ S := by
      by_contra h
      obtain ⟨f,hne,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
      apply hne
      apply hz (Subtype.mk f ?_)
      intro i
      rw [← Submodule.mem_bot K, ← hf]
      exact ⟨ω i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    apply hconst z c
    intro d
    simpa only [ω, map_sum, map_smul, map_sub, smul_eq_mul,
      Derivation.liftKaehlerDifferential_comp_D] using congrArg d.liftKaehlerDifferential h.symm
  have hω : LinearIndependent K ω := independent e hc x y hy he hlin
  have hli : LinearIndependent K (Sum.elim ω (fun j => D C K (t j))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    rw [Fintype.sum_sum_type] at ha
    simp only [Sum.elim_inl, Sum.elim_inr] at ha
    have ht : ∀ j, a (.inr j) = 0 := by
      apply hsep (fun j => a (.inr j)) (fun i => -a (.inl i))
      intro d
      simpa only [ω, map_sum, map_smul, map_sub, smul_eq_mul,
        Derivation.liftKaehlerDifferential_comp_D, map_neg, neg_mul, Finset.sum_neg_distrib]
        using congrArg d.liftKaehlerDifferential (eq_neg_of_add_eq_zero_right ha)
    simp only [ht, zero_smul, Finset.sum_const_zero, add_zero] at ha
    rintro (i|j)
    · exact Fintype.linearIndependent_iff.mp hω (fun i => a (.inl i)) ha i
    · exact ht j
  rw [← TarskiAxSupport.Fields.rank_kaehler, ← Fintype.card_sum, ← Cardinal.mk_fintype]
  exact hli.cardinal_le_rank

end TarskiAx

#print axioms TarskiAx.trdeg_of_separate
