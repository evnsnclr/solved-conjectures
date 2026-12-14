import RankExclusion
import RankLower
import RegularPassage

/-!
The only valuation hypothesis in the real-coefficient comparison is
the finite transcendence degree inequality from FiniteLevel. The real
copy has a standard part for every bounded combination of arguments.
For an arbitrary base the same exclusion uses StandardForms.
-/
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiDC.Reg ArchimedeanClass

variable {M N : Type} [Field N] [LinearOrder N] [IsOrderedRing N] {n : ℕ}

section Real
variable [Algebra ℝ N] (hf : StrictMono (algebraMap ℝ N))

include hf in
theorem hull_real {u : N} (hu : Hull ℝ u) : 0 ≤ mk u := by
  let f : ℝ →+*o N := { algebraMap ℝ N with monotone' := hf.monotone }
  obtain ⟨r, hr⟩ := hu
  have h : |u| ≤ |f r| := hr.trans (le_abs_self _)
  exact (mk_map_nonneg_of_archimedean f r).trans (mk_le_mk_of_abs h)

include hf in
theorem real_standard_forms (s : Fin n → Bool) (x : Fin n → N) : StandardForms ℝ s x := by
  let f : ℝ →+*o N := { algebraMap ℝ N with monotone' := hf.monotone }
  intro ι _ b _ c h
  refine ⟨stdPart (lin (x ∘ b) c), ?_⟩
  intro r hr
  exact lt_of_pos_of_archimedean f (by
    rw [mk_abs]
    exact mk_sub_stdPart_pos f (hull_real hf h)) hr

end Real

variable [L.Structure N]

theorem bounded_of_finite [Field M] [LinearOrder M] [IsOrderedRing M] [Algebra M N]
    (bound : Level.FiniteBound) (ha : Agrees N) (hn : N ⊨ dcTheory)
    (hf : StrictMono (algebraMap M N)) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = E (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) E (P i) x = 0)
    (hreg : (jac (algebraMap M N) E P x).det ≠ 0)
    (hstd : (∃ i, ¬ Hull M (x i)) → StandardForms M s x) :
    ∀ i, Hull M (x i) := by
  have he := exp_laws ha ((base_iff N).mp (Theory.model_union_iff.mp hn).1).1
  have dc := ((dc_model_iff N).mp hn).2
  exact regular_bounded (lower_of_finite bound ha dc) he hf e₀ he₀ s P x hc hz hreg hstd

theorem regular_finite (bound : Level.FiniteBound) : RegularFinite := by
  intro N _ _ _ _ ha hn f hf he n x hx i
  let : Algebra ℝ N := f.toAlgebra
  have hf' : StrictMono (algebraMap ℝ N) := hf
  obtain ⟨P, hz, hreg⟩ := hx
  apply hull_real hf'
  exact bounded_of_finite bound ha hn hf' Real.exp he (fun _ => true) P x
    (fun _ => clean_all _) hz hreg (fun _ => real_standard_forms hf' _ x) i

theorem no_escape (bound : Level.FiniteBound) : NoEscape :=
  regular_no_escape (regular_finite bound)

end TarskiDC.Rank

#print axioms TarskiDC.Rank.bounded_of_finite
#print axioms TarskiDC.Rank.regular_finite
#print axioms TarskiDC.Rank.no_escape
