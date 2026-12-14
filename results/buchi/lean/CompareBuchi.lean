import Lean.CoreM
import Lean.Util.FoldConsts
import Lean.Util.ReplaceExpr

/-!
Compare a standalone Büchi theorem to an independently elaborated statement.
The candidate and reference are imported separately, never into one environment.
The sole change of constant name applies to the predicate in the three
reference propositions, after direct comparison of the predicates themselves.

The declaration comparison and dependency helpers come from Evan Sinclair
Smith's solved-conjectures scripts/DependencyReplay.lean at
829a76b2ed73547e0b6a92ddf9e15b241ad7a32f. This tool checks correspondence only.
Run the original dependency audit and empty-kernel replay separately.
-/

open Lean
namespace CompareBuchi

def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?.getD .anonymous
  | none => .anonymous

def sameQuot : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

def sameCI (x y : ConstantInfo) : Bool :=
  x.toConstantVal == y.toConstantVal &&
  match x, y with
  | .axiomInfo a, .axiomInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b && a.all == b.all && a.value == b.value
  | .thmInfo a, .thmInfo b => a == b && a.all == b.all && a.value == b.value
  | .opaqueInfo a, .opaqueInfo b => a == b && a.all == b.all && a.value == b.value
  | .quotInfo a, .quotInfo b => sameQuot a.kind b.kind
  | .inductInfo a, .inductInfo b =>
    a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
    a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

/-- Include theorem and opaque bodies. Expr.foldConsts also visits projection names. -/
def used (ci : ConstantInfo) : Array Name :=
  let types := ci.type.getUsedConstants
  match ci.value? true with
  | some v => types ++ v.getUsedConstants
  | none => types

/-- Explicit support for groups, complete constructor lists and generated recursors. -/
def support (ci : ConstantInfo) : Array Name := Id.run do
  let mut a := ci.all.toArray
  match ci with
  | .inductInfo i =>
    a := a ++ i.ctors.toArray
    a := a.push (mkRecName i.name)
  | .ctorInfo c => a := a.push c.induct
  | .recInfo r =>
    a := a ++ r.all.toArray
    for rule in r.rules do
      a := (a.push rule.ctor) ++ rule.rhs.getUsedConstants
  | .quotInfo _ => a := a ++ #[`Eq, `Quot, `Quot.mk, `Quot.ind, `Quot.lift]
  | _ => pure ()
  return a

def lookup (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
  unless ci.name == n do throw <| IO.userError s!"mismatched name {n} versus {ci.name}"
  return ci

def referenceModule := `BuchiReference
def referencePredicate := `BuchiReference.IsBuchi
def referenceStatement := `BuchiReference.Statement
def actualModule := `BuchiRoot
def actualPredicate := `Buchi.IsBuchi
def actualTheorem := `Buchi.buchi_problem

def getDefinition (env : Environment) (n mod : Name) : IO DefinitionVal := do
  let .defnInfo decl ← lookup env.toKernelEnv n |
    throw <| IO.userError s!"expected a definition at {n}"
  unless origin env n == mod && decl.levelParams.isEmpty &&
      decl.safety == .safe && decl.all == [n] do
    throw <| IO.userError s!"unexpected metadata or module for {n}"
  return decl

def referenceProp (env : Environment) (n : Name) : IO Expr := do
  let d ← getDefinition env n referenceModule
  unless d.type == mkSort .zero && d.value.getUsedConstants.contains referencePredicate do
    throw <| IO.userError s!"invalid reference proposition {n}"
  return d.value.replace fun e =>
    if e == mkConst referencePredicate then some (mkConst actualPredicate) else none

/-- Compare every dependency of Statement except the two independently named roots.
    Reject missing or changed constants, including logical bodies and module origins. -/
def compareShared (ref candidate : Environment) : IO Nat := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[referenceStatement]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let ci ← lookup ref.toKernelEnv n
    unless n == referenceStatement || n == referencePredicate do
      let other ← lookup candidate.toKernelEnv n
      let m := origin ref n
      unless !m.isAnonymous && m == origin candidate n && sameCI ci other do
        throw <| IO.userError s!"changed declaration or origin {n} in {m}"
    todo := todo ++ used ci ++ support ci
  unless seen.contains referencePredicate && seen.contains `IsSquare &&
      seen.contains `Finset.range && seen.contains `Int && seen.contains `Nat do
    throw <| IO.userError "missing expected reference dependencies"
  return seen.size - 2

def check (ref candidate : Environment) (predicateModule : Name) (test : Bool) : IO Unit := do
  let reference ← getDefinition ref referencePredicate referenceModule
  let expected ← referenceProp ref referenceStatement
  let offByOne ← referenceProp ref `BuchiReference.OffByOne
  let fixed27 ← referenceProp ref `BuchiReference.Fixed27
  let predName := if test then referencePredicate else actualPredicate
  let pred ← getDefinition candidate predName predicateModule
  unless reference.type == pred.type && reference.value == pred.value do
    throw <| IO.userError "IsBuchi differs in type or body"
  let actual ← if test then referenceProp candidate referenceStatement else do
    if candidate.header.moduleNames.contains referenceModule then
      throw <| IO.userError "candidate imports reference"
    let .thmInfo th ← lookup candidate.toKernelEnv actualTheorem |
      throw <| IO.userError "root must be a theorem"
    unless origin candidate actualTheorem == actualModule && th.levelParams.isEmpty &&
        th.type.getUsedConstants.contains actualPredicate do
      throw <| IO.userError "wrong theorem origin, universe parameters or predicate"
    pure th.type
  unless actual == expected do
    throw <| IO.userError s!"root type differs from reference\nexpected {expected}\nactual {actual}"
  if actual == offByOne || actual == fixed27 || offByOne == fixed27 then
    throw <| IO.userError "negative control collision"
  let shared ← compareShared ref candidate
  IO.println s!"predicate={predName} origin={predicateModule} type_equal=true value_equal=true"
  IO.println s!"statement_equal=true off_by_one_equal=false fixed27_equal=false shared={shared}"
  IO.println s!"expected={expected}"
  IO.println s!"predicate_body={reference.value}"
  if test then IO.println "reference_self_test_only=true"
  else IO.println s!"correspondence_success theorem={actualTheorem} origin={actualModule}"

end CompareBuchi
open CompareBuchi

unsafe def main (args : List String) : IO UInt32 := do
  let [arg] := args | throw <| IO.userError "expected PREDICATE_MODULE or --self-test"
  let test := arg == "--self-test"
  let mod := if test then referenceModule else actualModule
  let predMod := if test then referenceModule else arg.toName
  initSearchPath (← findSysroot)
  IO.println s!"reference={← findOLean referenceModule} candidate={← findOLean mod}"
  Lean.withImportModules #[{module := referenceModule}] {} fun ref => do
    Lean.withImportModules #[{module := mod}] {} fun candidate => do
      check ref candidate predMod test
  return 0
