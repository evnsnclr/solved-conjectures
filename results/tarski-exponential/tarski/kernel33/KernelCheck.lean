import Lean

/-!
Replay the sole frozen Tarski theorem from the native 4.33.1 export.
The proof enters as declarations and terms. Only the kernel adds them.
No imported objects contribute constants to the empty kernel environment.
The packer preserves every term and all metadata of generated constants.
-/
open Lean

namespace Rebuild

abbrev Parser := StateT Nat (Except String)
@[inline] def nextWord (b : ByteArray) : Parser Nat := do
  let i ← get
  if i+3 >= b.size then throw "unexpected end of input"
  set (i+4)
  return b[i]!.toNat + b[i+1]!.toNat*256 + b[i+2]!.toNat*65536 + b[i+3]!.toNat*16777216

def readString (b : ByteArray) : Parser String := do
  let n ← nextWord b
  let i ← get
  if i+n > b.size then throw "truncated string"
  let some s := String.fromUTF8? (b.extract i (i+n)) | throw "invalid UTF-8"
  set (i+n)
  return s

@[inline] def readList {α : Type} [Inhabited α] (b : ByteArray) (a : Array α) :
    Parser (List α) := do
  let mut l := []
  for _ in [:← nextWord b] do
    let i ← nextWord b
    l := a[i]! :: l
  return l.reverse

def readHeader (b : ByteArray) (names : Array Name) (exprs : Array Expr) :
    Parser ConstantVal := do
  let name := names[← nextWord b]!
  let type := exprs[← nextWord b]!
  let levelParams ← readList b names
  return {name,type,levelParams}

structure Step where
  decl : Declaration
  expected : Array ConstantInfo

def readBit (b : ByteArray) : Parser Bool := do
  match ← nextWord b with
  | 0 => return false
  | 1 => return true
  | _ => throw "invalid bit"

def readKind (b : ByteArray) : Parser QuotKind := do
  match ← nextWord b with
  | 0 => return .type
  | 1 => return .ctor
  | 2 => return .lift
  | 3 => return .ind
  | _ => throw "invalid quotient tag"

def readBlock (b : ByteArray) (names : Array Name) (es : Array Expr) :
    Parser Step := do
  let mut info := #[]
  let mut types := #[]
  for _ in [:← nextWord b] do
    let h ← readHeader b names es
    let numParams ← nextWord b
    let numIndices ← nextWord b
    let all ← readList b names
    let ctors ← readList b names
    let numNested ← nextWord b
    let isRec ← readBit b
    let isReflexive ← readBit b
    let v : InductiveVal := {h with
      numParams, numIndices, all, ctors, numNested, isRec, isReflexive, isUnsafe := false}
    types := types.push v
    info := info.push (ConstantInfo.inductInfo v)
  let some top := types[0]? | throw "empty inductive block"
  let mut constructors := #[]
  for _ in [:← nextWord b] do
    let h ← readHeader b names es
    let induct := names[← nextWord b]!
    let cidx ← nextWord b
    let numParams ← nextWord b
    let numFields ← nextWord b
    let v : ConstructorVal := {h with induct, cidx, numParams, numFields, isUnsafe := false}
    constructors := constructors.push v
    info := info.push (.ctorInfo v)
  for _ in [:← nextWord b] do
    let h ← readHeader b names es
    let all ← readList b names
    let numParams ← nextWord b
    let numIndices ← nextWord b
    let numMotives ← nextWord b
    let numMinors ← nextWord b
    let k ← readBit b
    let mut rules := []
    for _ in [:← nextWord b] do
      let ctor := names[← nextWord b]!
      let nfields ← nextWord b
      let rhs := es[← nextWord b]!
      rules := (RecursorRule.mk ctor nfields rhs) :: rules
    info := info.push (.recInfo {h with
      all, numParams, numIndices, numMotives, numMinors, k, rules := rules.reverse, isUnsafe := false})
  let mut inds := []
  for v in types do
    let cs := constructors.filter (fun c => c.induct == v.name)
    unless cs.toList.map (·.name) == v.ctors do throw "constructor order mismatch"
    let ctors := cs.toList.map fun c => Constructor.mk c.name c.type
    inds := InductiveType.mk v.name v.type ctors :: inds
  return ⟨.inductDecl top.levelParams top.numParams inds.reverse false, info⟩

def readBinders (b : ByteArray) : Parser BinderInfo := do
  match ← nextWord b with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "binder info"

def readData (b : ByteArray) : Parser (Array Step) := do
  let mut names : Array Name := (Array.mkEmpty (← nextWord b)).push .anonymous
  let mut levels : Array Level := (Array.mkEmpty (← nextWord b)).push .zero
  let mut es : Array Expr := Array.mkEmpty (← nextWord b)
  let mut ds := #[]
  for _ in [:b.size] do
    let tag ← nextWord b
    match tag with
    | 0 =>
      unless (← get) == b.size do throw "trailing bytes"
      unless names.size == 1311231 && levels.size == 11436 && es.size == 45925559 do
        throw "counts differ"
      return ds
    | 1 =>
      let pre := names[← nextWord b]!
      names := names.push (.str pre (← readString b))
    | 2 =>
      let pre := names[← nextWord b]!
      names := names.push (.num pre (← nextWord b))
    | 3 => levels := levels.push (.param names[← nextWord b]!)
    | 4 => levels := levels.push (.succ levels[← nextWord b]!)
    | 5 | 6 =>
      let x := levels[← nextWord b]!
      let y := levels[← nextWord b]!
      levels := levels.push (if tag == 5 then .max x y else .imax x y)
    | 7 => es := es.push (.bvar (← nextWord b))
    | 8 => es := es.push (.sort levels[← nextWord b]!)
    | 9 =>
      let name := names[← nextWord b]!
      es := es.push (.const name (← readList b levels))
    | 10 =>
      let f := es[← nextWord b]!
      let x := es[← nextWord b]!
      es := es.push (.app f x)
    | 11 | 12 =>
      let n := names[← nextWord b]!
      let a := es[← nextWord b]!
      let c := es[← nextWord b]!
      let bi ← readBinders b
      es := es.push (if tag == 11 then .lam n a c bi else .forallE n a c bi)
    | 13 =>
      let n := names[← nextWord b]!
      let a := es[← nextWord b]!
      let v := es[← nextWord b]!
      let c := es[← nextWord b]!
      es := es.push (.letE n a v c (← readBit b))
    | 14 =>
      let n := names[← nextWord b]!
      let i ← nextWord b
      es := es.push (.proj n i es[← nextWord b]!)
    | 15 =>
      let some n := (← readString b).toNat? | throw "invalid literal"
      es := es.push (.lit (.natVal n))
    | 16 => es := es.push (.lit (.strVal (← readString b)))
    | 17 =>
      let h ← readHeader b names es
      let v : AxiomVal := {h with isUnsafe := false}
      ds := ds.push ⟨.axiomDecl v, #[.axiomInfo v]⟩
    | 18 =>
      let h ← readHeader b names es
      let kind ← readKind b
      ds := ds.push ⟨.quotDecl, #[.quotInfo {h with kind}]⟩
    | 19 | 20 | 21 =>
      let h ← readHeader b names es
      let value := es[← nextWord b]!
      let all ← readList b names
      if tag == 19 then
        let j ← nextWord b
        let hints := if j == 0 then ReducibilityHints.opaque else
          if j == 1 then .abbrev else .regular (j-2).toUInt32
        let v : DefinitionVal := {h with value, hints, safety := .safe, all}
        ds := ds.push ⟨.defnDecl v, #[.defnInfo v]⟩
      else if tag == 20 then
        let v : TheoremVal := {h with value, all}
        ds := ds.push ⟨.thmDecl v, #[.thmInfo v]⟩
      else
        let v : OpaqueVal := {h with value, all, isUnsafe := false}
        ds := ds.push ⟨.opaqueDecl v, #[.opaqueInfo v]⟩
    | 22 => ds := ds.push (← readBlock b names es)
    | _ => throw s!"unknown tag {tag}"
  throw "missing end"

/-- Literal frozen target AST, as printed by both pinned Lean versions. -/
def target : Expr :=
  Lean.Expr.app
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `FirstOrder.Language.Theory.IsDecidable [Lean.Level.zero, Lean.Level.zero])
          (Lean.Expr.const `FirstOrder.Language.orderedExpField []))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const
                  `FirstOrder.Language.sum.encodableFunctions
                  [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                (Lean.Expr.const `FirstOrder.Language.ring []))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const
                    `FirstOrder.Language.sum
                    [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                  (Lean.Expr.const `FirstOrder.Language.exp []))
                (Lean.Expr.const `FirstOrder.Language.order [])))
            (Lean.Expr.const `FirstOrder.Language.ring.encodableFunctions []))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const
                    `FirstOrder.Language.sum.encodableFunctions
                    [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                  (Lean.Expr.const `FirstOrder.Language.exp []))
                (Lean.Expr.const `FirstOrder.Language.order []))
              (Lean.Expr.const `FirstOrder.Language.exp.encodableFunctions []))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const `FirstOrder.Language.IsRelational.encodableFunctions [Lean.Level.zero, Lean.Level.zero])
                (Lean.Expr.const `FirstOrder.Language.order []))
              (Lean.Expr.const `FirstOrder.Language.instIsRelationalOrder [])))))
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const
                `FirstOrder.Language.sum.encodableRelations
                [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
              (Lean.Expr.const `FirstOrder.Language.ring []))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const
                  `FirstOrder.Language.sum
                  [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                (Lean.Expr.const `FirstOrder.Language.exp []))
              (Lean.Expr.const `FirstOrder.Language.order [])))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const `FirstOrder.Language.IsAlgebraic.encodableRelations [Lean.Level.zero, Lean.Level.zero])
              (Lean.Expr.const `FirstOrder.Language.ring []))
            (Lean.Expr.const `FirstOrder.Language.instIsAlgebraicRing [])))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const
                  `FirstOrder.Language.sum.encodableRelations
                  [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                (Lean.Expr.const `FirstOrder.Language.exp []))
              (Lean.Expr.const `FirstOrder.Language.order []))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const `FirstOrder.Language.IsAlgebraic.encodableRelations [Lean.Level.zero, Lean.Level.zero])
                (Lean.Expr.const `FirstOrder.Language.exp []))
              (Lean.Expr.const `FirstOrder.Language.instIsAlgebraicExp [])))
          (Lean.Expr.const `FirstOrder.Language.order.encodableRelations []))))
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `FirstOrder.Language.completeTheory [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
          (Lean.Expr.const `FirstOrder.Language.orderedExpField []))
        (Lean.Expr.const `Real []))
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const
                  `FirstOrder.Language.sumStructure
                  [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                (Lean.Expr.const `FirstOrder.Language.ring []))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const
                    `FirstOrder.Language.sum
                    [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                  (Lean.Expr.const `FirstOrder.Language.exp []))
                (Lean.Expr.const `FirstOrder.Language.order [])))
            (Lean.Expr.const `Real []))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `FirstOrder.Ring.CompatibleRing.toStructure [Lean.Level.zero])
                        (Lean.Expr.const `Real []))
                      (Lean.Expr.const `Real.instAdd []))
                    (Lean.Expr.const `Real.instMul []))
                  (Lean.Expr.const `Real.instNeg []))
                (Lean.Expr.const `Real.instOne []))
              (Lean.Expr.const `Real.instZero []))
            (Lean.Expr.const `FirstOrder.Language.compatibleRingReal [])))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const
                    `FirstOrder.Language.sumStructure
                    [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                  (Lean.Expr.const `FirstOrder.Language.exp []))
                (Lean.Expr.const `FirstOrder.Language.order []))
              (Lean.Expr.const `Real []))
            (Lean.Expr.const `FirstOrder.Language.expStructureReal []))
          (Lean.Expr.const `FirstOrder.Language.orderStructureReal []))))

def kindIndex : QuotKind → Nat
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3

/-- Compare all fields. Lean's BEq on Expr ignores binder names and styles. -/
def same : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo x, .axiomInfo y => x == y
  | .defnInfo x, .defnInfo y => x == y
  | .thmInfo x, .thmInfo y => x == y
  | .opaqueInfo x, .opaqueInfo y => x == y
  | .quotInfo x, .quotInfo y =>
      x.toConstantVal == y.toConstantVal && kindIndex x.kind == kindIndex y.kind
  | .inductInfo x, .inductInfo y =>
      x.toConstantVal == y.toConstantVal && x.numParams == y.numParams &&
      x.numIndices == y.numIndices && x.all == y.all && x.ctors == y.ctors &&
      x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
      x.toConstantVal == y.toConstantVal && x.induct == y.induct &&
      x.cidx == y.cidx && x.numParams == y.numParams && x.numFields == y.numFields &&
      x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y => x == y
  | _, _ => false

/-- de Bruijn indices in the three standard axiom types are explicit here.
The second argument is already in the extended binder context. -/
def bind (s t : Expr) := Expr.forallE .anonymous s t .default

def approved (a : AxiomVal) : Bool :=
  let u := Level.param `u
  let p := mkSort Level.zero
  let b := mkBVar
  if a.name == `propext then
    -- ∀ a b : Prop, (a ↔ b) → a = b
    a.levelParams == [] && a.type ==
      bind p (bind p (bind (mkApp2 (mkConst `Iff) (b 1) (b 0))
        (mkApp3 (mkConst `Eq [.one]) p (b 2) (b 1))))
  else if a.name == `Classical.choice then
    -- ∀ α : Sort u, Nonempty α → α
    a.levelParams == [`u] && a.type ==
      bind (mkSort u) (bind (mkApp (mkConst `Nonempty [u]) (b 0)) (b 1))
  else if a.name == `Quot.sound then
    -- ∀ α r a b, r a b → Quot.mk r a = Quot.mk r b
    let q := mkApp2 (mkConst `Quot [u]) (b 4) (b 3)
    let c := mkApp2 (mkConst `Quot.mk [u]) (b 4) (b 3)
    let conclusion := mkApp3 (mkConst `Eq [u]) q (mkApp c (b 2)) (mkApp c (b 1))
    let r := bind (b 0) (bind (b 1) p)
    a.levelParams == [`u] && a.type ==
      bind (mkSort u) (bind r (bind (b 1) (bind (b 2)
        (bind (mkApp2 (b 2) (b 1) (b 0)) conclusion))))
  else false

def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def ensure (x : Bool) (s : String) : IO Unit := do
  unless x do throw (IO.userError s)

def rootName := `TarskiExponentialFunctionProblem.tarski_exponential_function_problem
def realName := `TarskiExponentialFunctionProblem.realSchanuel
def realDef := `TarskiExponentialFunctionProblem.RealSchanuelConjecture
def implication := `TarskiDC.macintyre_wilkie
def crossSource := `TarskiCross.source
def mitReal := `MIT34.TarskiExponentialFunctionProblem.realSchanuel
def applications : List (Name × Name × Name) := [
  (rootName, implication, realName),
  (realName, `TarskiCross.from_source, crossSource),
  (crossSource, `MIT34.TarskiCross.represented, mitReal),
  (mitReal, `MIT34.TarskiExponentialFunctionProblem.realSchanuelConjecture_of_schanuelConjecture,
    `OAI.NumberTheory.Transcendence.schanuel)]

def requireTheorem (env : Kernel.Environment) (n : Name) : IO TheoremVal := do
  let some (.thmInfo v) := env.find? n | throw (IO.userError s!"missing theorem {n}")
  ensure (v.levelParams == []) s!"unexpected universe parameters for {n}"
  return v

def verifyTarget (env : Kernel.Environment) : IO Unit := do
  let goal ← requireTheorem env rootName
  let real ← requireTheorem env realName
  let result ← requireTheorem env implication
  ensure (goal.type == target) "unexpected theorem type"
  ensure (result.type == bind (mkConst realDef) target) "unexpected implication type"
  ensure (real.type == mkConst realDef) "unexpected real Schanuel type"
  report s!"ROOT {rootName} : {goal.type}"
  for (n, f, a) in applications do
    let thm ← requireTheorem env n
    discard <| requireTheorem env f
    discard <| requireTheorem env a
    ensure (thm.value == mkApp (mkConst f) (mkConst a)) s!"unexpected application at {n}"
    report s!"{n} = {f} {a}"
  report "unconditional target verified with all arguments"

def check (ds : Array Step) : IO Unit := do
  let mut env := (← mkEmptyEnvironment (trustLevel := 0)).toKernelEnv
  let initial := env.constants.fold (fun n _ _ => n+1) 0
  ensure (env.header.trustLevel == 0 && initial == 0) "start environment"
  report s!"EMPTY trust={env.header.trustLevel} constants={initial} records={ds.size}"
  let mut done := 0
  let mut quot := 0
  let mut axioms := []
  let mut inducts := 0
  let mut ctors := 0
  let mut recs := 0
  let mut rules := 0
  let mut i := 0
  for step in ds do
    let mut add := true
    match step.decl with
    | .axiomDecl v =>
      ensure (approved v && !v.isUnsafe) s!"unexpected axiom {v.name} or type {v.type}"
      axioms := v.name :: axioms
      report s!"AXIOM {v.name} : {v.type}"
    | .quotDecl =>
      add := quot == 0
      quot := quot + 1
    | _ => pure ()
    if add then
      match env.addDeclCore 0 0 step.decl none with
      | .ok next => env := next
      | .error e =>
        throw <| IO.userError s!"kernel rejected record {i} {step.decl.getTopLevelNames}: {← (e.toMessageData {}).toString}"
    for ci in step.expected do
      let n := ci.name
      let some actual := env.find? n | throw (IO.userError s!"missing {n}")
      if actual.isUnsafe || actual.isPartial || !same ci actual then
        throw (IO.userError s!"record {i} mismatch at {n}, typeEqual={ci.type == actual.type}, levels={ci.levelParams}, generated={actual.levelParams}")
      if let .inductInfo _ := ci then inducts := inducts + 1
      if let .ctorInfo _ := ci then ctors := ctors + 1
      if let .recInfo r := ci then
        recs := recs + 1
        rules := rules + r.rules.length
      done := done + 1
    i := i+1
    if i % 5000 == 0 then report s!"CHECKED records={i} constants={done}"
  let n := env.constants.fold (fun n _ _ => n+1) 0
  let actualAxioms := env.constants.fold (fun ns key ci =>
    if ci.isAxiom then key :: ns else ns) []
  ensure (env.header.trustLevel == 0 && n == done && n == 244915) s!"count mismatch {n} {done}"
  ensure (inducts == 3861 && ctors == 4238 && quot == 4 && recs == 3863 && rules == 4241) "generated records"
  ensure (axioms.length == 3 && actualAxioms.length == 3 &&
      [`propext,`Quot.sound,`Classical.choice].all (fun k => axioms.contains k && actualAxioms.contains k))
    "axiom inventory"
  ensure (ds.back?.bind (fun s => s.expected.back?.map (·.name)) == some rootName) "last declaration"
  report s!"METADATA inductives={inducts} constructors={ctors} quotients={quot} recursors={recs} reductionRules={rules}"
  verifyTarget env
  report s!"ACCEPT trust={env.header.trustLevel} axioms={axioms.length} constants={n}"

end Rebuild

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected packed proof file")
  Rebuild.report s!"LEAN {Lean.versionString} {Lean.githash}"
  Rebuild.ensure (Lean.githash == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6") "wrong Lean"
  let bytes ← IO.FS.readBinFile file
  Rebuild.ensure (bytes.size == 629159972) "packed size"
  let ds ← IO.ofExcept ((Rebuild.readData bytes).run' 0)
  Rebuild.check ds
