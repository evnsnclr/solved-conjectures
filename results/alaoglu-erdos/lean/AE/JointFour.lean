module

public import OAI.NumberTheory.Transcendence.MixedTate.FourSpec
import OAI.NumberTheory.Transcendence.MixedTate.Four
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-! OpenAI, openai/math 0a7d702ba75d, JointPeriods.lean lines 372–375.
Only the required declaration and its imports are retained. -/

public section

theorem OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.FourExponentials :=
  @OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0})
