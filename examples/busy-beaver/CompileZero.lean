module

import Lean.Data.Json.FromToJson.Basic
meta import Lean.Data.Json.FromToJson.Basic
import Silmaril.Computability.BusyBeaver.Partrec.Defs
meta import Silmaril.Computability.BusyBeaver.Partrec.Defs
meta import Silmaril.Computability.BusyBeaver.Uniform.Defs

open Silmaril.Computability.BusyBeaver

/-- Extract the whole table for `zero 0` and check it with the bounded table runner. -/
public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: CompileZero <output.json>")
  let table := PartrecCompiler.compile (.zero, 0)
  let start := TableCode.init 0 []
  let some attempt := (List.range 200).find? (fun n => (table.runFrom start n).isNone)
    | throw (IO.userError "the extracted table did not halt in the first 199 attempts")
  IO.FS.writeFile path (Lean.toJson table).compress
  IO.println s!"{table.1 + 1} states, {table.2.1 + 1} symbols, first undefined attempt {attempt}"
