import Reference
import Root

/-!
Offline checks for the statement credited to @LordMike. Neither the proof
nor the detached reference imports this file. The two deliberately altered
definitions below are negative controls for the equality checks only.
-/

example : SzpiroReference.target := OMA.S_wp_szpiro_s_conjecture.main
example : OMA.S_wp_szpiro_s_conjecture.N = SzpiroReference.N := rfl
example : (type_of% @OMA.S_wp_szpiro_s_conjecture.main) = SzpiroReference.target := rfl

namespace SzpiroComparison

def alteredTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (7 + ε)

open Classical in
noncomputable def alteredN (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors, if h : p.Prime then
    (haveI := Fact.mk h
     if (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] then p else p ^ 3)
  else 1

open Lean in
run_cmd do
  let .thmInfo main ← getConstInfo ``OMA.S_wp_szpiro_s_conjecture.main
    | throwError "the root must be a theorem"
  let .defnInfo ref ← getConstInfo ``SzpiroReference.target
    | throwError "expected a detached target definition"
  let .defnInfo refN ← getConstInfo ``SzpiroReference.N
    | throwError "expected a detached conductor definition"
  let .defnInfo actualN ← getConstInfo ``OMA.S_wp_szpiro_s_conjecture.N
    | throwError "expected a conductor definition"
  unless main.levelParams.isEmpty && ref.levelParams.isEmpty &&
      refN.levelParams.isEmpty && actualN.levelParams.isEmpty do
    throwError "unexpected universe parameters"
  -- The generated auxiliary proofs for each definition have distinct names.
  -- Ask the kernel for definitional equality, including proof irrelevance.
  -- A kernel exception is a failed test even for the two negative controls.
  let env ← getEnv
  let compare := fun (lhs rhs : Expr) (want : Bool) (label : String) => do
    let .ok result := Kernel.isDefEq env {} lhs rhs
      | throwError "kernel exception comparing {label}"
    unless result == want do throwError "unexpected comparison result for {label}"
  let expected := ref.value.replace fun e =>
    if e.isConstOf refN.name then some (mkConst actualN.name) else none
  compare refN.type actualN.type true "conductor type"
  compare refN.value actualN.value true "conductor body"
  compare expected main.type true "theorem type"
  let .defnInfo other ← getConstInfo ``alteredTarget | throwError "missing type control"
  let .defnInfo otherN ← getConstInfo ``alteredN | throwError "missing conductor control"
  compare expected other.value false "exponent seven"
  compare refN.value otherN.value false "additive exponent three"
  logInfo "Szpiro comparison passed. Both altered expressions were rejected."

end SzpiroComparison

#print axioms OMA.S_wp_szpiro_s_conjecture.main
