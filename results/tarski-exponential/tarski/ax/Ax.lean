module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import AxDerivation
import AxIntegral

/-!
# Differential Ax independence

The family of derivations need not commute and can have any index type.
A relation among the logarithmic discrepancy forms descends by the Lie
derivative to a row over the common constants. An integral projection
of that row selects a transcendental product, whose nonzero order
contradicts the residue principle from OpenAI's Schanuel development.
-/

namespace TarskiAx
open TarskiAxSupport TarskiAxSupport.Schanuel

variable {ι J C K : Type} [Fintype ι] [Field K] [CharZero K]

private theorem product_transcendental (L : IntermediateField ℚ K)
    (D : J → Derivation ℚ K K) (hc : ∀ a, a ∈ L ↔ ∀ j, D j a = 0)
    (x y : ι → K) (hy : ∀ i, y i ≠ 0) (hd : ∀ j, disc y x (D j) = 0)
    (n : ι → ℤ) (hn : (∑ i, (n i : K) * x i) ∉ L) :
    Transcendental L (∏ i, y i ^ n i) := by
  intro h
  apply hn
  apply (hc _).mpr
  intro j
  have hz : D j (∏ i, y i ^ n i) = 0 :=
    FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
      (s := (L : Set K)) (by rwa [IntermediateField.adjoin_self]) (fun a ha => (hc a).mp ha j)
  have ht := disc_prod (D j) x y hy n
  rw [hz, zero_div, sub_zero, hd, dotProduct_zero] at ht
  exact ht

private theorem no_relation (L : IntermediateField ℚ K)
    (D : J → Derivation ℚ K K) (hc : ∀ a, a ∈ L ↔ ∀ j, D j a = 0)
    (x y : ι → K) (hy : ∀ i, y i ≠ 0) (hd : ∀ j, disc y x (D j) = 0)
    (hlin : ∀ n : ι → ℤ, (∑ i, (n i : K) * x i) ∈ L → n = 0)
    (c : ι → K) (h : Annihilates L x y c) : c = 0 := by
  by_contra hne
  obtain ⟨b, hb, hbL, hr⟩ := descend D hc hd h hne
  obtain ⟨n, hn, hn'⟩ := integerRow b hb
  have ht := product_transcendental L D hc x y hy hd n (fun h => hn (hlin n h))
  obtain ⟨m, hm, hm'⟩ := integralTest L x y hy n ht
  exact hm (hn' m (hm' b hbL hr))

variable [Field C] [CharZero C] [Algebra C K]

omit [CharZero C] in
private theorem lift_test (E : Derivation ℚ K K) (hE : ∀ a : C, E (algebraMap C K a) = 0) :
    ∃ E' : Derivation C K K, ∀ z, E' z = E z := by
  let E' : Derivation C K K :=
    { toFun := E
      map_add' := map_add E
      map_smul' := by
        intro a z
        simp only [RingHom.id_apply, Algebra.smul_def, E.leibniz, hE, Algebra.algebraMap_self,
          mul_zero, add_zero]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  exact ⟨E', fun _ => rfl⟩

/-- Ax's discrepancy forms are linearly independent over the full field
if no nonzero integral combination of the additive coordinates belongs
to the field of common constants. -/
public theorem independent (D : J → Derivation C K K)
    (hc : ∀ a : K, (∀ j, D j a = 0) → ∃ c : C, algebraMap C K c = a)
    (x y : ι → K) (hy : ∀ i, y i ≠ 0)
    (he : ∀ j i, D j (y i) = y i * D j (x i))
    (hlin : ∀ m : ι → ℤ, (∃ c : C, ∑ i, (m i : K) * x i = algebraMap C K c) → m = 0) :
    LinearIndependent K (fun i => (y i)⁻¹ • KaehlerDifferential.D C K (y i) -
      KaehlerDifferential.D C K (x i)) := by
  let L := (IsScalarTower.toAlgHom ℚ C K).fieldRange
  let δ : J → Derivation ℚ K K := fun j => (D j).restrictScalars ℚ
  have hl (a : K) : a ∈ L ↔ ∃ c : C, algebraMap C K c = a := AlgHom.mem_fieldRange
  have hc' (a : K) : a ∈ L ↔ ∀ j, δ j a = 0 := by
    rw [hl]
    refine ⟨?_, hc a⟩
    rintro ⟨c,rfl⟩ j
    exact (D j).map_algebraMap c
  have hd (j : J) : disc y x (δ j) = 0 := by
    funext i
    change D j (x i) - D j (y i) / y i = 0
    rw [he, mul_div_cancel_left₀ _ (hy i), sub_self]
  have hlin' (m : ι → ℤ) (h : (∑ i, (m i : K) * x i) ∈ L) : m = 0 := by
    obtain ⟨c, h'⟩ := (hl _).mp h
    exact hlin m ⟨c,h'.symm⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  suffices c = 0 from congrFun this i
  apply no_relation L δ hc' x y hy hd hlin' c
  intro E hE
  obtain ⟨E', hE'⟩ := lift_test E (fun a : C => hE _ ((hl _).mpr ⟨a,rfl⟩))
  have hp := congrArg E'.liftKaehlerDifferential h
  simp only [map_sum, map_smul, map_sub, Derivation.liftKaehlerDifferential_comp_D,
    hE', smul_eq_mul, map_zero] at hp
  rw [← neg_eq_zero]
  simpa only [dotProduct, disc_apply, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub,
    div_eq_inv_mul] using hp

end TarskiAx

#print axioms TarskiAx.independent
