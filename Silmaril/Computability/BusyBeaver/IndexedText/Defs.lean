module

public import Silmaril.Computability.BusyBeaver.Cryptids.Indexed.Defs
public import Silmaril.Computability.BusyBeaver.Notation

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.IndexedText

open Cryptids (IndexedTable)

private def workingCell {states symbols : Nat} :
    Option (Instruction (Fin states) (Fin symbols)) → Option (NamedInstruction states symbols) :=
  Option.map fun i => ⟨i.write, i.move, some i.target⟩

/-- A typed program has ordinary instructions and undefined entries. -/
@[no_expose] def ofProgram (p : Program) : IndexedTable (p.maxState + 1) (p.maxSymbol + 1) :=
  ⟨p.rows.map (·.map workingCell)⟩

/-- Canonical indexed text. Rows end in LF and cells are separated by single spaces.
An entry is `---` or `write:move:target` with decimal indices and uppercase `L` or `R`. -/
def print (p : Program) : String := (ofProgram p).render (p.maxState + 1)

/-- Read a rectangular indexed table with inferred positive dimensions. The start state and
blank symbol are both zero. Every written symbol and target must be within the table. -/
def parse (source : String) : Option Program := do
  let (states + 1, symbols + 1) ← IndexedTable.dimensions source | none
  let table ← IndexedTable.parse (states + 1) (symbols + 1) none source
  let program : Program := ⟨states, symbols, table.toMachine⟩
  if print program == source then some program else none

/-- Translate a legacy compact literal while preserving its elaborated machine. -/
def fromLegacy (source : String) : Except NotationError String :=
  (Program.parse source).map print

end Silmaril.Computability.BusyBeaver.IndexedText
