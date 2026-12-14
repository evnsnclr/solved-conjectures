import RationalLift
import ChartFacts
import StrictInfinity

/-!
# No polynomial bijection from ℚ² to ℚ

Choose the monic projection before using the generic genus bound.
Both the construction of adjoints and the arithmetic inputs are proved.
-/

namespace MO21003

theorem adjoint_existence : AdjointExistence := by
  intro f hf hp _ hlarge
  obtain ⟨c,μ,p,hμ,hm,hpos,hd,hs,hdeg⟩ := normalized_shear hf
  have htr := shearX_transcendental hf hμ hm hpos hs
  obtain ⟨a,b,ht₁,ht₂,ht₃,hfin,hsep,hx,_⟩ := pencil_chart_at hf (shearX c) htr
  have : FunctionField.IsFullConstantField (base f) K2 := ⟨hp.algebraic_mem⟩
  obtain ⟨hu,hu'⟩ := shearU_gen hf hμ
  obtain ⟨hy,hY,hf',hi⟩ := monic_chart hμ hm hpos hs hdeg hx
  have ht := chartQ_derivative_ne hμ hm hpos hs hdeg hx
  obtain ⟨Q,R,i,j,hQ,hR,bQ,bR,hn,hne⟩ :=
    two_generic_adjoints hu hu' hm hpos hdeg hy hY hf' hi ht hlarge
  exact rationalAdjoints_of_generic_coefficients hμ hm hd hs hQ hR bQ bR hn hne

theorem no_pairing :
    ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f)) :=
  disproof_of_geometry (geometry_of_adjoint_existence adjoint_existence)

end MO21003

#print MO21003.no_pairing
#print axioms MO21003.adjoint_existence
#print axioms MO21003.no_pairing
