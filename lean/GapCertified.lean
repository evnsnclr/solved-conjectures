import GapStrong
import GapSupplement

/-!
Consequences of the closed theorem and comparison with the separately
compiled Mathlib-only statement module. This file is downstream of GapStrong.
-/
namespace Gap364

theorem formal_target : Reference364.FormalTarget :=
  Erdos364.erdos_364.variants.strong

theorem positive_triples : Reference364.PositiveTriples :=
  matches_positive log_bound

theorem positive_indices : PositiveStrong :=
  strong_iff_positive.mp Erdos364.erdos_364.variants.strong

theorem simple_prime_result : SimpleBound :=
  logBound_iff_simpleBound.mp log_bound

theorem certified :
    Reference364.FormalTarget ∧ Reference364.PositiveTriples ∧
    PositiveStrong ∧ SimpleBound ∧ ExponentCeiling ∧ FiniteConsecutive :=
  ⟨formal_target, positive_triples, positive_indices, simple_prime_result, ceiling,
    consecutive_finite Erdos364.erdos_364.variants.strong⟩

end Gap364
#print axioms Gap364.formal_target
#print axioms Gap364.positive_triples
#print axioms Gap364.positive_indices
#print axioms Gap364.simple_prime_result
#print axioms Gap364.certified
