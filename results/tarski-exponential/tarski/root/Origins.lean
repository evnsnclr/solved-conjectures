import Lean
/-! Identify declarations from local copies of the Ax support modules. -/
open Lean

private def parts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (parts p).push (toJson s)
  | .num p n => (parts p).push (toJson n)

unsafe def main (args : List String) : IO UInt32 := do
  let [mod] := args | throw (IO.userError "expected root module")
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    for idx in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[idx]!
      if m.toString.startsWith "Ax" && m != `AxBridge then
        let some data := env.header.moduleData[idx]? | throw (IO.userError "missing metadata")
        for name in data.constNames ++ data.extraConstNames do
          let origin := env.getModuleIdxFor? name
          unless origin.map (·.toNat) == some idx do
            throw (IO.userError s!"mismatched origin for {name}")
          IO.println (Json.arr #[toJson m.toString, .arr (parts name)]).compress
  return 0
