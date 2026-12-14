import RiemannRoch.RiemannRochTheorem.Basic
import RiemannRoch.Genus.Polar

/-!
# Small projections of function fields

Use Guanghao Li's Riemann–Roch and pole-degree theorems, from
vaca22/riemann-roch-function-fields at dbca5beed1da77e2ecd1eec207d0451fa57e8aa6
(Apache-2.0). In genus zero the anticanonical divisor has degree two.
In genus one the argument works for any degree-two divisor defined over
the base field. Its effectivity can be arranged by linear equivalence.
-/

open scoped Polynomial RatFunc WithZero
open FunctionField.Chart

namespace MO21003

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [FunctionField.IsFullConstantField k K]

/-- Choose a nonconstant function with poles bounded by the given divisor.
The extension degree is positive and bounded by the divisor degree. -/
theorem rr_pole_projection (D : DivisorA k K) (he : 0 ≤ D) (hd : 1 < ell k K D) :
    ∃ u : K, Transcendental k u ∧
      0 < Module.finrank (IntermediateField.adjoin k {u}) K ∧
      (Module.finrank (IntermediateField.adjoin k {u}) K : ℤ) ≤ deg k K D := by
  obtain ⟨u,hu,hn⟩ : ∃ u : K, u ∈ RRspace k K D ∧ u ∉ RRspace k K 0 := by
    by_contra! h
    have hs : RRspace k K D ≤ RRspace k K 0 := fun _ hx => h _ hx
    have hle : ell k K D ≤ ell k K 0 := Submodule.finrank_mono hs
    rw [ell_zero k K] at hle
    exact hd.not_ge hle
  have ht : Transcendental k u := by
    intro ha
    obtain ⟨c,rfl⟩ := FunctionField.IsFullConstantField.algebraic_mem
      (k := k) (K := K) u ha
    apply hn
    intro v
    simpa using placeValuation_algebraMap_le_one k K v c
  have hne : u ≠ 0 := fun hz => hn (by rw [hz]; exact (RRspace k K 0).zero_mem)
  have hp : polarDivisor k K u ≤ D := by
    unfold polarDivisor
    rw [dite_eq_right hne]
    refine sup_le (neg_le_iff_add_nonneg.mpr ?_) he
    exact le_add_principal_of_memRRspace k K (D₀ := 0) (D₁ := D) hne (by
      rw [sub_zero]
      exact hu)
  have := finiteDimensional_rationalSubfield k K ht
  refine ⟨u, ht, ?_, (finrankAdjoin_le_deg_polar k K ht).trans (deg_mono k K hp)⟩
  change 0 < Module.finrank (rationalSubfield k K u) K
  exact Module.finrank_pos

/-- A degree-two divisor suffices in genus at most one, whether or not
its given representative is effective. -/
theorem rr_degree_two_projection (hg : genus k K ≤ 1)
    (D : DivisorA k K) (hd : deg k K D = 2) :
    ∃ u : K, Module.finrank (IntermediateField.adjoin k {u}) K = 1 ∨
      Module.finrank (IntermediateField.adjoin k {u}) K = 2 := by
  have he : 1 < ell k K D := by
    have := riemann_ineq k K D
    omega
  obtain ⟨z,hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)
    (M := RRspace k K D)).mp (show 0 < ell k K D by omega)
  have hn : z.val ≠ 0 := fun e => hz (Subtype.ext e)
  let w := Units.mk0 z.val hn
  let E := D + principalDivisorA k K (Additive.ofMul w)
  have hE : 0 ≤ E := le_add_principal_of_memRRspace k K hn (D₀ := 0) (D₁ := D) (by
    rw [sub_zero]
    exact z.property)
  have hdeg : deg k K E = 2 := by
    unfold E
    rw [deg_add, deg_principalDivisor_eq_zero k K w, hd, add_zero]
  have hdim : 1 < ell k K E := he.trans_eq (ell_add_principal k K D w).symm
  obtain ⟨u,_,hpos,hle⟩ := rr_pole_projection k K E hE hdim
  exact ⟨u, by omega⟩

/-- Degree one or two over a rational subfield, in both indicated cases.
The genus-zero case needs no rational place. -/
theorem rr_small_projection (h : genus k K = 0 ∨
    genus k K = 1 ∧ ∃ D : DivisorA k K, deg k K D = 2) :
    ∃ u : K, Module.finrank (IntermediateField.adjoin k {u}) K = 1 ∨
      Module.finrank (IntermediateField.adjoin k {u}) K = 2 := by
  rcases h with hg | ⟨hg,D,hd⟩
  · obtain ⟨W,hW⟩ := exists_isCanonical k K
    refine rr_degree_two_projection k K (by omega) (-W) ?_
    have h0 := riemann_roch k K hW 0
    have h1 := riemann_roch k K hW W
    rw [ell_zero k K, deg_zero, sub_zero] at h0
    rw [sub_self, ell_zero k K] at h1
    rw [deg_neg]
    omega
  · exact rr_degree_two_projection k K hg.le D hd

end MO21003

#print axioms MO21003.rr_small_projection
