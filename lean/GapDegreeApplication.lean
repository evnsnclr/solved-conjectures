import GapDegreeGeneric
import GapDegreeTwo
import GapDegreeThree
import GapDegreeLimit
import GapFixed

/-!
Keep the degree of the fixed ternary equation in the final logarithmic
slope. Binary exceptional polynomials only influence the additive constant.
-/
namespace Gap364.Degree
open MvPolynomial
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem combine {d : ℕ} (hg : GenericAt d) (hs : SlopeEstimate) : Affine d := by
  classical
  obtain ⟨P,hp,hd,C,hC⟩ := hg
  obtain ⟨B,s,hfin,hB⟩ := exceptional_three P hp hd
  choose f hf using fixed_bound hs
  obtain ⟨T,hT⟩ := (hfin.image f).bddAbove
  refine ⟨max C (max B T), ?_⟩
  intro n a b h
  have h20 : 20 ≤ slope d := le_max_left _ _
  have hd' : (d : ℝ) ≤ slope d := le_max_right _ _
  have h16 : 16 ≤ slope d := by linarith only [h20]
  have hl := Real.log_natCast_nonneg b
  by_cases hz : eval ![(n : ℚ),(a : ℚ),(b : ℚ)] P = 0
  · rcases hB n a b h hz with ht | hq
    · exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right hd' hl)
        ((le_max_left B T).trans (le_max_right _ _)))
    · have hq' := hT (Set.mem_image_of_mem f hq)
      exact (hf ((a:ℚ)/b) n a b h rfl).trans
        (add_le_add (mul_le_mul_of_nonneg_right h20 hl)
          (hq'.trans ((le_max_right B T).trans (le_max_right _ _))))
  · exact (hC n a b h hz).trans
      (add_le_add (mul_le_mul_of_nonneg_right h16 hl) (le_max_left _ _))

theorem affine_of_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    Affine (deg 3 2 18000) :=
  combine (generic_frames forms) (Gap364.fixed_frames forms)

theorem eventual_of_forms {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    EventuallyAt (deg 3 2 18000) :=
  affine_eventual (affine_of_forms forms)

end Gap364.Degree
#print axioms Gap364.Degree.affine_of_forms
#print axioms Gap364.Degree.eventual_of_forms
