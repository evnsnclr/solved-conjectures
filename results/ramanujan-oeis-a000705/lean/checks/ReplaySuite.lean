import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Private OEIS A000705 replay via the Alaoglu–Erdős driver. Adapted from Evan Sinclair Smith's
evnsnclr/solved-conjectures, scripts/DependencyReplay.lean, revision
33d4a5131ef52f60a8e6c847c98292bc5daff7c4. Kernel replay logic retained.
The required application declarations, origins and dependency paths now
refer to the all-maximizers root, primary AE branch and selected OpenAI result.
Mode "final" checks the exact root alone. Mode "suite" checks its union with
the literal OEIS and historical corollaries, intervals and threshold enumeration.

Read ConstantInfo from a complete (private-level) import. Traverse types and
values, then supply the kernel with the extra declarations needed to regenerate
inductive groups, recursors, mutual declarations, and quotient primitives.
All replay uses Lean.Kernel.Environment.replay from this installed compiler.
-/

open Lean
namespace DependencyReplay

def upstream : Name := `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture
def sourceMod : Name := `AE.FourExponentials
def finalTarget : Name := `OMA.S_oeis_a000705.main
def additional : List (Name × Name) := [
  (`OEIS705.one_isSHC, `OEIS.Domain),
  (`OEIS705.two_isSHC, `OEIS.Domain),
  (`OEIS705.member_iff, `OEIS.Domain),
  (`OEIS705.has_maximum, `OEIS.Existence),
  (`OEIS705.infinite, `OEIS.Existence),
  (`OEIS705.consecutive, `Sequence),
  (`OEIS705.first_factor, `Sequence),
  (`OEIS705.a000705, `Sequence),
  (`OEIS705.prefix_characterization, `Prefix),
  (`OEIS705.same_exponent, `Historical),
  (`OEIS705.no_three, `Historical),
  (`OEIS705.all_iff_largest, `Historical),
  (`OEIS705.boundary_tie, `Historical),
  (`OEIS705.crossing_wins, `Intervals),
  (`OEIS705.first_window_check, `Intervals),
  (`OEIS705.parameter_windows, `Intervals),
  (`OEIS705.valuation_visits, `Events),
  (`OEIS705.threshold_order, `Events)]
def foundation : List Name := [`propext, `Classical.choice, `Quot.sound]

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?.getD .anonymous
  | none => .anonymous

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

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

structure Closure where
  names : Array Name
  directCount : Nat
  parent : Std.HashMap Name Name
  decls : Std.HashMap Name ConstantInfo

def lookup (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
  unless ci.name == n do throw <| IO.userError s!"mismatched name {n} versus {ci.name}"
  return ci

def closure (env : Kernel.Environment) (targets : Array Name) : IO Closure := do
  let mut names := targets
  let mut parent : Std.HashMap Name Name := {}
  for target in targets do parent := parent.insert target .anonymous
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut directCount := 0
  for phase in [0:2] do
    let mut i := 0
    while i < names.size do
      let n := names[i]!
      let ci ← lookup env n
      if phase == 0 || i >= directCount then
        decls := decls.insert n ci
        for dep in used ci do
          if !parent.contains dep then
            names := names.push dep
            parent := parent.insert dep n
      if phase == 1 then
        for dep in support ci do
          if !parent.contains dep then
            names := names.push dep
            parent := parent.insert dep n
      i := i+1
      if i % 20000 == 0 then say s!"closure phase={phase} seen={i} queued={names.size}"
    if phase == 0 then
      directCount := names.size
      say s!"type_value_closure={directCount}"
  unless decls.size == names.size && parent.size == names.size do
    throw <| IO.userError "inconsistent closure"
  return { names, directCount, parent, decls }

def pathTo (c : Closure) (n : Name) : List Name := Id.run do
  let mut ans : List Name := []
  let mut cur := n
  for _ in [0:c.names.size+1] do
    if cur.isAnonymous then break
    ans := cur :: ans
    cur := c.parent[cur]?.getD .anonymous
  return ans

def moduleSuspicious (n : Name) : Bool :=
  (`ComparatorChallenges).isPrefixOf n || (`Comparator).isPrefixOf n ||
  (n.toString.contains "ComparatorChallenges")

def kernelSize (k : Kernel.Environment) : Nat := Id.run do
  let mut count := 0
  for (_, _) in k.constants do count := count+1
  return count

def checkReplay (src : Kernel.Environment) (c : Closure) : IO Unit := do
  let empty := (← mkEmptyEnvironment 0).toKernelEnv
  unless kernelSize empty == 0 && !empty.quotInit do
    throw <| IO.userError "replay environment was not empty"
  say s!"kernel_start empty=0 trust=0 declarations={c.decls.size}"
  let beginMs ← IO.monoMsNow
  let result ← empty.replay c.decls
  for n in c.names do
    let actual ← lookup result n
    unless sameCI c.decls[n]! actual do
      throw <| IO.userError s!"replayed declaration differs: {n}"
  let mut generated := 0
  for (n, ci) in result.constants do
    unless c.decls.contains n do
      match ci with
      | .recInfo _ | .ctorInfo _ | .quotInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected extra kernel declaration {n}"
      unless sameCI ci (← lookup src n) do
        throw <| IO.userError s!"generated declaration differs: {n}"
      generated := generated+1
  let checked := kernelSize result
  unless checked == c.names.size + generated do
    throw <| IO.userError "kernel inventory discrepancy"
  say s!"kernel_success checked={checked} generated_extras={generated} elapsed_ms={(← IO.monoMsNow) - beginMs}"


def audit (baseline env : Environment) (mod target : Name) (mode out : String) : IO Unit := do
  let start ← IO.monoMsNow
  let src := env.toKernelEnv
  let root ← lookup src target
  say s!"target={target} origin={origin env target} kind={kind root} type_hash={root.type.hash}"
  unless origin env target == `RamanujanOEIS do
    throw <| IO.userError s!"root did not come from RamanujanOEIS (load module {mod})"
  let extra := if mode == "suite" then additional else []
  let targets := #[target] ++ (extra.map Prod.fst).toArray
  say s!"initial_targets={targets}"
  let c ← closure src targets
  let mut axioms : Array Name := #[]
  let mut forbidden : Array Name := #[]
  let mut unsafeNames : Array Name := #[]
  let mut partialNames : Array Name := #[]
  let mut partialWrappers : Array Name := #[]
  let mut comparators : Array Name := #[]
  let mut unknownOrigins : Array Name := #[]
  let mut modules : Std.HashSet Name := {}
  let mut oaiCount := 0
  let mut recursors := 0
  let mut constructors := 0
  let mut inductives := 0
  let mut multi := 0
  let mut directUpstream := false
  let file ← IO.FS.Handle.mk (out ++ "/declarations.tsv") .write
  file.putStrLn "phase\tkind\tname\tmodule\tparent\ttype_hash\tbody_hash\tunsafe\tpartial"
  for i in [0:c.names.size] do
    let n := c.names[i]!
    let ci := c.decls[n]!
    let m := origin env n
    let phase := if i < c.directCount then "direct" else "support"
    if n == upstream && i < c.directCount then directUpstream := true
    modules := modules.insert m
    if m.isAnonymous then unknownOrigins := unknownOrigins.push n
    if (`OAI).isPrefixOf m then oaiCount := oaiCount + 1
    if ci.isUnsafe then unsafeNames := unsafeNames.push n
    if ci.isPartial then partialNames := partialNames.push n
    -- Lean 4.34.1 may represent a source-level "partial def" by an opaque
    -- logical declaration plus an unrelated partial compiler implementation.
    -- Catch this pattern conservatively without calling the sibling a proof edge.
    if let .opaqueInfo _ := ci then
      if let some sibling := src.find? (Name.str n "_unsafe_rec") then
        if sibling.isPartial || sibling.isUnsafe then
          partialWrappers := partialWrappers.push n
    if moduleSuspicious m || moduleSuspicious n then comparators := comparators.push n
    if ci.all.length > 1 then multi := multi+1
    match ci with
    | .axiomInfo _ =>
      axioms := axioms.push n
      if !foundation.contains n then
        forbidden := forbidden.push n
      else
        let trusted ← lookup baseline.toKernelEnv n
        unless sameCI ci trusted && origin baseline n == m do
          throw <| IO.userError s!"foundation mismatch for {n}"
    | .recInfo _ => recursors := recursors+1
    | .ctorInfo _ => constructors := constructors+1
    | .inductInfo _ => inductives := inductives+1
    | _ => pure ()
    let body := match ci.value? true with
      | some v => toString v.hash
      | none => "-"
    let p := if targets.contains n then "-" else toString c.parent[n]!
    file.putStrLn s!"{phase}\t{kind ci}\t{n}\t{m}\t{p}\t{ci.type.hash}\t{body}\t{ci.isUnsafe}\t{ci.isPartial}"
  file.flush
  let moduleFile ← IO.FS.Handle.mk (out ++ "/modules.tsv") .write
  for m in (modules.toArray.qsort Name.lt) do
    if !m.isAnonymous then moduleFile.putStrLn s!"{m}\t{← findOLean m}"
  moduleFile.flush
  say s!"closure_size={c.names.size} direct={c.directCount} additional_support={c.names.size - c.directCount} modules={modules.size} oai_decls={oaiCount}"
  say s!"inductives={inductives} constructors={constructors} recursors={recursors} mutual_members={multi}"
  say s!"axioms={axioms.qsort Name.lt} undeclared_foundation={forbidden} unsafe={unsafeNames} partial={partialNames}"
  say s!"opaque_with_partial_or_unsafe_sibling={partialWrappers}"
  say s!"comparators={comparators} unknown_origins={unknownOrigins}"
  say s!"four_exponentials_conjecture_direct={directUpstream} in_full_closure={c.decls.contains upstream}"
  if c.decls.contains upstream then
    let ci := c.decls[upstream]!
    say s!"upstream_origin={origin env upstream} kind={kind ci} type_hash={ci.type.hash}"
    say s!"upstream_path={String.intercalate " -> " ((pathTo c upstream).map toString)}"
    unless origin env upstream == sourceMod && kind ci == "theorem" do
      throw <| IO.userError "four_exponentials_conjecture is not the expected theorem in the selected module"
  unless forbidden.isEmpty && unsafeNames.isEmpty && partialNames.isEmpty &&
    partialWrappers.isEmpty && comparators.isEmpty && unknownOrigins.isEmpty do
    throw <| IO.userError "disallowed or unattributed dependency in the full closure"
  unless axioms.size == 3 && foundation.all (fun n => axioms.contains n) do
    throw <| IO.userError "expected exactly the three foundation axioms"
  unless target == finalTarget && kind root == "theorem" &&
      root.levelParams.isEmpty && directUpstream do
    throw <| IO.userError "unexpected root or deep input"
  let required : List (Name × Name) := extra ++ [
    (`OMA.R_oeis_a000705_R1.main, `OEIS.Reduction),
    (`OMA.R_oeis_a000705_R1.shc_common_exponent, `OEIS.Reduction),
    (`OMA.R_oeis_a000705_R1.adjacent_common_support, `OEIS.Reduction),
    (`OMA.oeisH1, `OEIS.H1),
    (`OMA.oeisH2, `Threshold),
    (`OMA.threshold_base_two, `Threshold),
    (`ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture, `AlaogluErdos),
    (`OMA.fourForR1, `AE.H1),
    (`OMA.originalH2, `AE.Original),
    (`OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.main, `AE.Reduction),
    (`OAI.NumberTheory.Transcendence.Exponential.four_exponentials, `AE.FourExponentials),
    (`OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assembled, `AE.JointFour),
    (`OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assemblyStep,
     `OAI.NumberTheory.Transcendence.MixedTate.Four),
    (`OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled,
     `OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence)]
  for (n, m) in required do
    unless (c.names.extract 0 c.directCount).contains n && origin env n == m &&
        kind (← lookup src n) == "theorem" do
      throw <| IO.userError s!"required theorem missing or incorrect origin {n}"
    say s!"required_path={String.intercalate " -> " ((pathTo c n).map toString)}"
  let mainTy := (← lookup src `OMA.R_oeis_a000705_R1.main).type
  let .forallE _ h1 (.forallE _ h2 endpoint _) _ := mainTy |
    throw <| IO.userError "R1 shape mismatch"
  unless h1 == mkConst `OMA.R_oeis_a000705_R1.H1 && h2 == mkConst `OMA.R_oeis_a000705_R1.H2 &&
      !endpoint.hasLooseBVars && endpoint == root.type &&
      (← lookup src `OMA.oeisH1).type == h1 && (← lookup src `OMA.oeisH2).type == h2 do
    throw <| IO.userError "endpoint or hypothesis mismatch"
  let some rootValue := root.value? true | throw <| IO.userError "missing root proof"
  unless rootValue == mkApp2 (mkConst `OMA.R_oeis_a000705_R1.main)
      (mkConst `OMA.oeisH1) (mkConst `OMA.oeisH2) do
    throw <| IO.userError "unexpected proof of root"
  unless origin env `OMA.S_oeis_a000705.IsSHC == `OEIS.Definition &&
      c.decls.contains `OMA.S_oeis_a000705.IsSHC do
    throw <| IO.userError "missing or displaced IsSHC predicate"
  for m in modules do
    if [`OMAStatements, `OMAReductions, `FormalConjectures, `Reference, `DeepReference,
        `Extended, `Entry, `Exact, `CheckRoot, `CheckSuite, `MO].any (fun x => x.isPrefixOf m) then
      throw <| IO.userError s!"forbidden module {m}"
  say "literal_application_of_R1_to_H1_and_H2=true"
  say "final_type_matches_reduction=true"
  say s!"preflight_success elapsed_ms={(← IO.monoMsNow) - start}"
  checkReplay src c
  say s!"audit_success target={target} mode={mode} elapsed_ms={(← IO.monoMsNow) - start}"

end DependencyReplay

open DependencyReplay

unsafe def main (args : List String) : IO UInt32 := do
  let [moduleText, targetText, mode, out] := args |
    throw <| IO.userError "expected MODULE DECLARATION MODE OUTPUT_DIR"
  unless (mode == "final" && moduleText == "RamanujanOEIS") ||
      (mode == "suite" && moduleText == "Events") do
    throw <| IO.userError "invalid mode or import"
  let mod := moduleText.toName
  let target := targetText.toName
  initSearchPath (← findSysroot)
  say s!"loading={mod} file={← findOLean mod} mode={mode}"
  let t ← IO.monoMsNow
  -- Keep both environments alive while the mmapped ConstantInfo values are in use.
  Lean.withImportModules #[{module := `Init}] {} fun baseline => do
    Lean.withImportModules #[{module := mod}] {} fun env => do
      say s!"loaded_modules={env.header.moduleNames.size} import_ms={(← IO.monoMsNow) - t}"
      audit baseline env mod target mode out
  return 0
