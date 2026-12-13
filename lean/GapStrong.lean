import GapApplication
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
The primary result for Erdős 364 strong. The only deep input used here is
LinearForms.uniformFormsBound. No theorem from Formal Conjectures is an input.
-/
namespace Gap364
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem log_bound : LogBound :=
  apply_forms uniformFormsBound

theorem all_powerful_triples :
    ∃ (c : ℝ) (_h : c > 0), ∀ n a b : ℕ, 0 < a → a < b →
      n.Powerful → (n+a).Powerful → (n+b).Powerful →
      (n : ℝ) ^ c < (b : ℝ) :=
  all_shifts_of_logBound log_bound

end Gap364

open Nat
namespace Erdos364

theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c :=
  Gap364.finish Gap364.log_bound

end Erdos364

#print axioms OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound
#print axioms Gap364.log_bound
#print axioms Gap364.all_powerful_triples
#print axioms Erdos364.erdos_364.variants.strong
#print Erdos364.erdos_364.variants.strong
