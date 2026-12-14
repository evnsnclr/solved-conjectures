/-
Adapted from OpenAI, openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/Transcendence/Schanuel/Counterexample.lean.
Apache License 2.0 (see lean/LICENSE-OpenAI-Lean).
Extracted lines 9–26 on the discrepancy, with a local namespace and narrower imports.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public noncomputable section

namespace TarskiAxSupport.Schanuel

variable {ι K : Type} [Field K] [CharZero K]

/-- The discrepancy, in affine exponential coordinates. -/
def disc (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D i := D (z i) - D (y i) / y i
  map_add' D E := by
    funext i
    rw [Pi.add_apply, Derivation.add_apply, Derivation.add_apply, add_div, add_sub_add_comm]
  map_smul' c D := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, smul_sub,
      Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

lemma disc_apply (y z : ι → K) (D : Derivation ℚ K K) (i : ι) :
    disc y z D i = D (z i) - D (y i) / y i := rfl

end TarskiAxSupport.Schanuel
