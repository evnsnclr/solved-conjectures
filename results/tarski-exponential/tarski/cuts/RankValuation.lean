import RankCoeffs
import FiniteLevel

/-!
The valuation on any intermediate field of an ordered extension obtained
by restricting the convex hull of the coefficient field. Relate its units
and maximal ideal to the two order-theoretic predicates, and turn an
ordinary error estimate into a valuation inequality.
-/

noncomputable section
namespace TarskiDC.Rank
variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N]

theorem hull_mul {x y : N} (hx : Hull M x) (hy : Hull M y) : Hull M (x*y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [map_mul, abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

def ring (K : IntermediateField M N) : ValuationSubring K where
  carrier := {x : K | Hull M (K.val x)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    intro a b ha hb
    change Hull M (K.val (a+b))
    rw [map_add]
    exact (hullModule M N).add_mem ha hb
  mul_mem' := by
    intro a b ha hb
    change Hull M (K.val (a*b))
    rw [map_mul]
    exact hull_mul ha hb
  neg_mem' := by
    intro a ha
    change Hull M (K.val (-a))
    rw [map_neg]
    exact (hullModule M N).neg_mem ha
  mem_or_inv_mem' := by
    intro x
    change Hull M (K.val x) ∨ Hull M (K.val x⁻¹)
    rcases le_total |K.val x| 1 with h|h
    · exact Or.inl ⟨1, by rw [map_one]; exact h⟩
    · refine Or.inr ⟨1, ?_⟩
      rw [map_inv₀, abs_inv, map_one]
      exact inv_le_one_of_one_le₀ h

variable (K : IntermediateField M N)

theorem valuation_le_one (x : K) : (ring K).valuation x ≤ 1 ↔ Hull M (K.val x) :=
  (ring K).valuation_le_one_iff x

theorem valuation_eq_one {x : K} (hx : x ≠ 0) (h : Hull M (K.val x))
    (h' : Hull M (K.val x)⁻¹) : (ring K).valuation x = 1 := by
  apply le_antisymm ((valuation_le_one K _).mpr h)
  rw [← (ring K).valuation.map_one]
  apply ((ring K).valuation_le_iff _ _).mpr
  refine ⟨⟨x⁻¹, ?_⟩, inv_mul_cancel₀ hx⟩
  change Hull M (K.val x⁻¹)
  rw [map_inv₀]
  exact h'

theorem valuation_inverse_bound {x : K} (hx : (ring K).valuation x = 1) :
    Hull M (K.val x)⁻¹ := by
  rw [← map_inv₀, ← valuation_le_one K, map_inv₀, hx, inv_one]

theorem valuation_le_of_scale {x y : K} (h : |K.val x| ≤ 4 * |K.val y|) :
    (ring K).valuation x ≤ (ring K).valuation y := by
  by_cases hy : y = 0
  · rw [hy, map_zero, abs_zero, mul_zero] at h
    have hx : x = 0 := K.val.injective ((abs_nonpos_iff.mp h).trans (map_zero K.val).symm)
    rw [hx, hy]
  have hyp : 0 < |K.val y| := abs_pos.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hy)
  apply ((ring K).valuation_le_iff _ _).mpr
  refine ⟨⟨x/y, ?_⟩, div_mul_cancel₀ _ hy⟩
  change Hull M (K.val (x/y))
  refine ⟨4, ?_⟩
  rw [map_div₀, abs_div, map_ofNat]
  exact (div_le_iff₀ hyp).mpr h

variable [LinearOrder M] [IsOrderedRing M] (hf : StrictMono (algebraMap M N))

include hf in
theorem hull_base (a : M) : Hull M (algebraMap M N a) := by
  rcases le_total 0 a with ha|ha
  · have h : 0 ≤ algebraMap M N a := by simpa using hf.monotone ha
    exact ⟨a, (abs_of_nonneg h).le⟩
  · have h : algebraMap M N a ≤ 0 := by simpa using hf.monotone ha
    exact ⟨-a, by rw [abs_of_nonpos h, map_neg]⟩

include hf in
theorem valuation_base : Level.Base M (ring K).valuation := by
  intro a ha
  apply valuation_eq_one K ((map_ne_zero_iff _ (algebraMap M K).injective).mpr ha)
  · rw [K.val.commutes]
    exact hull_base hf a
  · rw [K.val.commutes, ← map_inv₀]
    exact hull_base hf a⁻¹

include hf in
theorem valuation_tiny {x : K} (hx : Tiny M (K.val x)) : (ring K).valuation x < 1 := by
  have hle : (ring K).valuation x ≤ 1 :=
    (valuation_le_one K x).mpr ⟨1, (hx _ one_pos).le⟩
  refine hle.lt_of_ne ?_
  intro h
  have hn : x ≠ 0 := by intro e; rw [e, map_zero] at h; exact zero_ne_one h
  have hp : 0 < |K.val x| := abs_pos.mpr ((map_ne_zero_iff _ K.val.injective).mpr hn)
  obtain ⟨a, ha⟩ := valuation_inverse_bound K h
  rw [abs_inv] at ha
  have ha' : 0 < a := hf.lt_iff_lt.mp (by rw [map_zero]; exact (inv_pos.mpr hp).trans_le ha)
  have hlt := hx a⁻¹ (inv_pos.mpr ha')
  rw [map_inv₀] at hlt
  exact hlt.not_ge (by simpa using inv_anti₀ (inv_pos.mpr hp) ha)

def tinyModule (hf : StrictMono (algebraMap M N)) : Submodule ℤ N :=
  AddSubgroup.toIntSubmodule {
    carrier := {x : N | Tiny M x}
    zero_mem' := by
      intro a ha
      rw [abs_zero]
      simpa using hf ha
    neg_mem' := by
      intro x hx a ha
      rw [abs_neg]
      exact hx a ha
    add_mem' := by
      intro x y hx hy a ha
      have h := add_lt_add (hx _ (half_pos ha)) (hy _ (half_pos ha))
      rw [← map_add, add_halves] at h
      exact (abs_add_le x y).trans_lt h
  }

include hf in
theorem tiny_lin {ι : Type} [Fintype ι] {x : ι → N} (hx : ∀ i, Tiny M (x i))
    (c : ι → ℤ) : Tiny M (lin x c) :=
  (tinyModule hf).sum_mem fun i _ => (tinyModule hf).smul_mem (c i) (hx i)

end TarskiDC.Rank
#print axioms TarskiDC.Rank.valuation_base
#print axioms TarskiDC.Rank.valuation_tiny
#print axioms TarskiDC.Rank.valuation_le_of_scale
#print axioms TarskiDC.Rank.tiny_lin
