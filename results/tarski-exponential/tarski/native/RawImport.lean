import Lean

/-!
Read proof term data from pack.py. Only the kernel introduces new
declarations. Reuse library theorems with matching types and definitions
with matching types and values, and give incompatible material local names.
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

def readBlock (b : ByteArray) (names : Array Name) (exprs : Array Expr) :
    Parser (Declaration × List Name) := do
  let params ← nextWord b
  let mut levels : List Name := []
  let mut inds := []
  for _ in [:← nextWord b] do
    let h ← readHeader b names exprs
    levels := h.levelParams
    let mut ctors := []
    for _ in [:← nextWord b] do
      let c ← readHeader b names exprs
      ctors := ({name := c.name, type := c.type} : Constructor) :: ctors
    inds := ({name := h.name, type := h.type, ctors := ctors.reverse} : InductiveType) :: inds
  return (.inductDecl levels params inds.reverse false,← readList b names)

def readBinders (b : ByteArray) : Parser BinderInfo := do
  match ← nextWord b with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "binder info"

def readData (b : ByteArray) : Parser (Array (Declaration × List Name)) := do
  let mut names : Array Name := (Array.mkEmpty (← nextWord b)).push .anonymous
  let mut levels : Array Level := (Array.mkEmpty (← nextWord b)).push .zero
  let mut es : Array Expr := Array.mkEmpty (← nextWord b)
  let mut ds := #[]
  for _ in [:b.size] do
    let tag ← nextWord b
    match tag with
    | 0 =>
      unless (← get) == b.size do throw "trailing bytes"
      unless names.size == 1168651 && levels.size == 10902 && es.size == 36405538 do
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
      es := es.push (.letE n a v c ((← nextWord b) == 1))
    | 14 =>
      let n := names[← nextWord b]!
      let i ← nextWord b
      es := es.push (.proj n i es[← nextWord b]!)
    | 15 =>
      let some n := (← readString b).toNat? | throw "invalid literal"
      es := es.push (.lit (.natVal n))
    | 16 => es := es.push (.lit (.strVal (← readString b)))
    | 17 | 18 =>
      let h ← readHeader b names es
      let d := if tag == 17 then Declaration.axiomDecl {h with isUnsafe := false}
                 else Declaration.quotDecl
      ds := ds.push (d,[h.name])
    | 19 | 20 | 21 =>
      let h ← readHeader b names es
      let value := es[← nextWord b]!
      let all ← readList b names
      if tag == 19 then
        let j ← nextWord b
        let hints := if j == 0 then ReducibilityHints.opaque else
          if j == 1 then .abbrev else .regular (j-2).toUInt32
        ds := ds.push (.defnDecl {h with value,hints,safety := .safe,all},[])
      else if tag == 20 then
        ds := ds.push (.thmDecl {h with value,all},[])
      else
        ds := ds.push (.opaqueDecl {h with value,all,isUnsafe := false},[])
    | 22 => ds := ds.push (← readBlock b names es)
    | _ => throw s!"unknown tag {tag}"
  throw "missing end"
end Rebuild

namespace Rebuild

abbrev Renames := Std.HashMap Name Name
def rn (σ : Renames) (n : Name) := σ.getD n n

partial def tr (σ : Renames) (e : Expr) : Expr :=
  if σ.isEmpty then e else
  e.replace fun
    | .const n ls => (σ[n]?).map (fun k => .const k ls)
    | .proj n i a =>
      (σ[n]?).map (fun k => .proj k i (tr σ a))
    | _ => none

def trans (σ : Renames) (d : Declaration) : Declaration :=
  match d with
  | .defnDecl v => .defnDecl { v with
      name := rn σ v.name, type := tr σ v.type
      value := tr σ v.value, all := [rn σ v.name] }
  | .thmDecl v => .thmDecl { v with
      name := rn σ v.name, type := tr σ v.type
      value := tr σ v.value, all := [rn σ v.name] }
  | .opaqueDecl v => .opaqueDecl { v with
      name := rn σ v.name, type := tr σ v.type
      value := tr σ v.value, all := [rn σ v.name] }
  | .inductDecl ls n ts _ =>
    .inductDecl ls n (ts.map fun t => {
      name := rn σ t.name, type := tr σ t.type
      ctors := t.ctors.map fun c => {name := rn σ c.name, type := tr σ c.type} }) false
  | _ => d

/-- Probe conversion in a disposable kernel environment. Failure only
declines a sharing opportunity. The scratch declaration never escapes. -/
def probe (env : Environment) (qs : List Name) (a b : Expr) : Bool := Id.run do
  let .ok ty := Kernel.check env {} a | return false
  let .ok s := Kernel.check env {} ty | return false
  let .ok (.sort u) := Kernel.whnf env {} s | return false
  let t := mkApp3 (mkConst `Eq [u]) ty a b
  let r := mkApp2 (mkConst `Eq.refl [u]) ty a
  let d := Declaration.thmDecl {
    name := `TarskiScratch.eqProbe, levelParams := qs, type := t, value := r }
  match env.addDeclCore 500000 0 d none (doCheck := true) with
  | .ok _ => return true
  | .error _ => return false

def eqv (env : Environment) (σ : Renames) (qs ls : List Name) (a b : Expr) : Bool :=
  if qs.length != ls.length then false else
  let v := tr σ (if qs == ls then b else b.instantiateLevelParams ls (qs.map mkLevelParam))
  a == v || probe env qs a v

def shared (env : Environment) (σ : Renames) (d : Declaration) : Bool := Id.run do
  match d with
  | .thmDecl h =>
    let some (.thmInfo v) := env.find? h.name | return false
    return eqv env σ v.levelParams h.levelParams v.type h.type
  | .defnDecl h =>
    let some (.defnInfo v) := env.find? h.name | return false
    return v.safety == .safe && eqv env σ v.levelParams h.levelParams v.type h.type &&
      eqv env σ v.levelParams h.levelParams v.value h.value
  | .opaqueDecl h =>
    let some (.opaqueInfo v) := env.find? h.name | return false
    return !v.isUnsafe && eqv env σ v.levelParams h.levelParams v.type h.type &&
      eqv env σ v.levelParams h.levelParams v.value h.value
  | .inductDecl ls n ts _ =>
    for t in ts do
      let some (.inductInfo v) := env.find? t.name | return false
      unless !v.isUnsafe && v.numParams == n && v.all == ts.map (·.name) &&
          v.ctors == t.ctors.map (·.name) && eqv env σ v.levelParams ls v.type t.type do
        return false
      for c in t.ctors do
        let some (.ctorInfo w) := env.find? c.name | return false
        unless eqv env σ w.levelParams ls w.type c.type do return false
    return true
  | .axiomDecl h =>
    let some (.axiomInfo v) := env.find? h.name | return false
    return !v.isUnsafe && [`propext,`Classical.choice,`Quot.sound].contains h.name &&
      eqv env σ v.levelParams h.levelParams v.type h.type
  | .quotDecl => return d.getNames.all env.contains
  | _ => return false


def check (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 0 0 d none (doCheck := true) with
  | .ok env' => return env'
  | .error e =>
    throw <| IO.userError s!"kernel rejected {d.getTopLevelNames}: {← (e.toMessageData {}).toString}"

def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def run (env : Environment) (ds : Array (Declaration × List Name)) : IO Environment := do
  let mut current := env
  let mut σ : Renames := {}
  let mut added := 0
  for (d,extra) in ds, i in [:ds.size] do
    if i%2000 == 0 then report s!"position={i} introduced={added} renamed={σ.size}"
    if shared env σ d then continue
    match d with
    | .axiomDecl _ | .quotDecl | .mutualDefnDecl _ =>
      throw <| IO.userError s!"unsupported foundation {d.getNames}"
    | _ => pure ()
    if d.getNames.any (fun n => ((`TarskiRaw).isPrefixOf n) || n == `TarskiCross.Raw) then
      report s!"disjoint interface item {d.getTopLevelNames}"
    for n in d.getNames ++ extra do
      if !((`OAI).isPrefixOf n) then σ := σ.insert n (`MIT34 ++ n)
    current ← check current (trans σ d)
    added := added+1
  report s!"records={ds.size} introduced={added} reused={ds.size-added} renamed={σ.size}"
  let represented := rn σ `TarskiCross.represented
  let sc := rn σ `TarskiExponentialFunctionProblem.realSchanuel
  check current (.thmDecl {
    name := `TarskiCross.source
    levelParams := [], type := mkConst `TarskiCross.Source
    value := mkApp (mkConst represented) (mkConst sc) })

end Rebuild

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw <| IO.userError "expected packed solution and output .olean"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RawSignature}] {} (trustLevel := 0)
  let env := env.setMainModule `NativeSchanuel
  Rebuild.report s!"imported={env.header.moduleNames.size} trust={env.header.trustLevel}"
  let ds ← IO.ofExcept ((Rebuild.readData (← IO.FS.readBinFile src)).run' 0)
  Rebuild.report s!"records={ds.size}"
  let result ← Rebuild.run env ds
  Rebuild.report "core-only representation checked"
  Lean.writeModule result dst
  Rebuild.report "saved NativeSchanuel"
