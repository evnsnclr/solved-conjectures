/-
The dot-product and commutator calculations below adapt lines 33–37 and
84–90 of OpenAI, openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/Transcendence/Schanuel/Ax/Tangents.lean.
Apache License 2.0 (see lean/LICENSE-OpenAI-Lean).
The minimal-support argument there uses one derivation. Here we descend
a relation to the common constants of an arbitrary family.
-/
module

public import AxDisc
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section
open TarskiAxSupport.Schanuel
namespace TarskiAx

variable {ι J K : Type} [Field K] [CharZero K]

/-- The linear relation tested on all rational derivations vanishing on L. -/
def Annihilates [Fintype ι] (L : IntermediateField ℚ K) (x y c : ι → K) : Prop :=
  ∀ E : Derivation ℚ K K, (∀ a ∈ L, E a = 0) → c ⬝ᵥ disc y x E = 0

private theorem diff_dot [Fintype ι] (D : Derivation ℚ K K) (c x : ι → K) :
    D (c ⬝ᵥ x) = c ⬝ᵥ (D ∘ x) + (D ∘ c) ⬝ᵥ x := by
  simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, Function.comp_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x i)]

private theorem closed (y x : ι → K) (D E : Derivation ℚ K K) :
    D ∘ disc y x E = disc y x ⁅D, E⁆ + E ∘ disc y x D := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, disc_apply, map_sub, div_eq_mul_inv,
    Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

variable [Fintype ι] {L : IntermediateField ℚ K} {x y c : ι → K}

theorem Annihilates.smul (h : Annihilates L x y c) (a : K) :
    Annihilates L x y (a • c) := by
  intro E hE
  rw [smul_dotProduct, h E hE, smul_zero]

/-- The space of test rows is stable under an exponential derivation.
It suffices that the commutator with each test still kills the base. -/
theorem Annihilates.diff (h : Annihilates L x y c) (D : Derivation ℚ K K)
    (hD : ∀ a ∈ L, D a = 0) (hd : disc y x D = 0) :
    Annihilates L x y (D ∘ c) := by
  intro E hE
  have hh : ∀ a ∈ L, ⁅D,E⁆ a = 0 := by
    intro a ha
    rw [Derivation.commutator_apply, hD a ha, hE a ha, map_zero, map_zero, sub_self]
  have ht := diff_dot D c (disc y x E)
  rw [h E hE, map_zero, closed, hd, show E ∘ (0 : ι → K) = 0 from funext fun _ => E.map_zero,
    add_zero, h _ hh, zero_add] at ht
  exact ht.symm

/-- A nonzero test row yields a nonzero test row over the common constants.
No commutation hypothesis is made on the given derivations. -/
theorem descend (D : J → Derivation ℚ K K)
    (hc : ∀ a, a ∈ L ↔ ∀ j, D j a = 0) (hd : ∀ j, disc y x (D j) = 0)
    (h : Annihilates L x y c) (hne : c ≠ 0) :
    ∃ b : ι → K, b ≠ 0 ∧ (∀ i, b i ∈ L) ∧ Annihilates L x y b := by
  classical
  let supp (a : ι → K) := Finset.univ.filter (fun i => a i ≠ 0)
  let P (n : ℕ) := ∃ a : ι → K, Annihilates L x y a ∧ (∃ i, a i = 1) ∧ (supp a).card = n
  have normalize (a : ι → K) (ha : Annihilates L x y a) (i : ι) (hi : a i ≠ 0) :
      P (supp a).card := by
    refine ⟨(a i)⁻¹ • a, ha.smul _, ⟨i, ?_⟩, ?_⟩
    · exact inv_mul_cancel₀ hi
    · suffices supp ((a i)⁻¹ • a) = supp a by rw [this]
      ext j
      simp [supp, hi]
  have hex : ∃ n, P n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨_, normalize c h i hi⟩
  obtain ⟨a,ha,⟨i, hi⟩,hcard⟩ := Nat.find_spec hex
  refine ⟨a,fun hz => one_ne_zero (hi.symm.trans (congrFun hz i)), ?_, ha⟩
  intro k
  refine (hc (a k)).mpr fun j => ?_
  by_contra hk
  have hsub : supp (D j ∘ a) ⊂ supp a := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, by simp [supp, hi], by simp [supp, hi]⟩
    intro u hu
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at hu ⊢
    exact fun hz => hu (hz ▸ (D j).map_zero)
  have lt : (supp (D j ∘ a)).card < Nat.find hex := hcard ▸ Finset.card_lt_card hsub
  exact Nat.find_min hex lt
    (normalize _ (ha.diff (D j) (fun z hz => (hc z).mp hz j) (hd j)) k hk)

end TarskiAx
