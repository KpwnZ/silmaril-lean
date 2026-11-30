module

public import Silmaril.Computability.BusyBeaver.NamedTable.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Cryptids

/-- A row-indexed table with decimal state and symbol numbers. An absent cell, an executed
terminal instruction, and an ordinary instruction remain distinct in the table. -/
structure IndexedTable (states symbols : Nat) where
  rows : Vector (Vector (Option (NamedInstruction states symbols)) symbols) states

namespace IndexedTable

private def split (sep : Char) (s : String) : List String :=
  (s.split sep).toList.map String.Slice.copy

private def splitRows (source : String) : Option (List String) :=
  match (split '\n' source).reverse with
  | "" :: reversed => some reversed.reverse
  | _ => none

/-- Infer candidate dimensions from the row count and first row. `parse` checks the full table. -/
@[no_expose] def dimensions (source : String) : Option (Nat × Nat) := do
  let rows ← splitRows source
  let first ← rows.head?
  return (rows.length, (split ' ' first).length)

private def decimal (s : String) : Option Nat := do
  let n ← s.toNat?
  if toString n == s then some n else none

private def parseCell (states symbols : Nat) (halt : Option Nat) (s : String) :
    Option (Option (NamedInstruction states symbols)) := do
  if s == "---" then return none
  let [write, direction, target] := split ':' s | none
  let w ← decimal write
  let t ← decimal target
  let move ← match direction with
    | "L" => some Turing.Dir.left
    | "R" => some Turing.Dir.right
    | _ => none
  if hw : w < symbols then
    if ht : t < states then
      return some ⟨⟨w, hw⟩, move, some ⟨t, ht⟩⟩
    else if halt == some t then
      return some ⟨⟨w, hw⟩, move, none⟩
    else none
  else none

private def parseRow (states symbols : Nat) (halt : Option Nat) (row : String) :
    Option (Vector (Option (NamedInstruction states symbols)) symbols) :=
  let cells := (split ' ' row).toArray
  if hc : cells.size = symbols then
    (⟨cells, hc⟩ : Vector String symbols).mapM (parseCell states symbols halt)
  else none

/-- Read one LF-terminated row per working state, with space-separated cells in read order.
Cells are `---` or `write:move:target`. An explicitly declared halt target must be outside
the working state range. -/
@[no_expose] def parse (states symbols : Nat) (halt : Option Nat) (source : String) :
    Option (IndexedTable states symbols) := do
  if states == 0 || symbols == 0 || halt.any (· < states) then none else
  let rows := (← splitRows source).toArray
  if hr : rows.size = states then
    let rows : Vector String states := ⟨rows, hr⟩
    let rows ← rows.mapM (parseRow states symbols halt)
    return ⟨rows⟩
  else none

/-- Render the normalized indexed format. The caller supplies the terminal label used in
the source. Tables with no terminal label may be rendered with any unused index. -/
def render {states symbols : Nat} (table : IndexedTable states symbols) (halt : Nat) : String :=
  String.join <| table.rows.toList.map fun row =>
    let cells := row.toList.map fun
      | none => "---"
      | some cell =>
        let direction := match cell.move with
          | .left => "L"
          | .right => "R"
        s!"{cell.write.val}:{direction}:{(cell.target.map Fin.val).getD halt}"
    " ".intercalate cells ++ "\n"

/-- Project to BB attempted-halt semantics. -/
def toMachine {states symbols : Nat} (table : IndexedTable states symbols) :
    Machine (Fin states) (Fin symbols) :=
  ⟨fun q a => do
    let cell ← (table.rows.get q).get a
    let target ← cell.target
    return ⟨cell.write, cell.move, target⟩⟩

/-- Preserve the write and move of an explicit terminal instruction. Stop on entry to
`none`. A missing cell has no action. -/
def toPhysicalMachine {states symbols : Nat} (table : IndexedTable states symbols) :
    Machine (Option (Fin states)) (Fin symbols) :=
  ⟨fun q a => match q with
    | none => none
    | some q => ((table.rows.get q).get a).map fun cell =>
      ⟨cell.write, cell.move, cell.target⟩⟩

end IndexedTable

end Silmaril.Computability.BusyBeaver.Cryptids
