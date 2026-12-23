import Lean
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := #[`Mathlib.Analysis.SpecialFunctions.Log.Basic, `Mathlib.Tactic.Linarith,
    `Mathlib.Tactic.Positivity, `Mathlib.Tactic.Ring, `Mathlib.Tactic.NormNum,
    `Mathlib.Tactic.FieldSimp, `Mathlib.Tactic.Abel, `Mathlib.Data.ZMod.Basic]
  let mut env ← importModules (imports.map fun n => {module := n}) {} 0
  unless !env.contains `IX.ninth do throw <| IO.userError "Unexpected theorem in base"
  for m in ["Ingleton","Uniform","Realize","Loss","Reduce","Ninth","ShannonAudit"] do
    let (data, _) ← readModuleData ((System.FilePath.mk args.head!) / (m ++ ".olean"))
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.isUnsafe || c.isPartial then continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"New axiom {c.name}"
      decls := decls.insert c.name c
    IO.println s!"Replaying {m} ({decls.size} declarations)"
    (← IO.getStdout).flush
    env ← env.replay decls
  unless env.contains `IX.ninth && env.contains `ShannonAudit.strict do
    throw <| IO.userError "Missing replayed theorem"
  IO.println "Kernel replay passed."
