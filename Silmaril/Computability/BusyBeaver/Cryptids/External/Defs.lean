module

public import Silmaril.Computability.BusyBeaver.Cryptids.Defs
public import Silmaril.Computability.BusyBeaver.Cryptids.Indexed.Defs
public import Silmaril.Computability.BusyBeaver.Uniform.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.External

/-- The event marker of a released binary table. -/
inductive Signal (states : Nat)
  | transition (state : Fin states) (read : Fin 2)
  | exit (state : Fin states)

/-- The maximum state index determines the number of rows. Parsed packets start in state 0
at position 0 on an all-zero tape. -/
structure Beeper (maxState : Nat) where
  table : IndexedTable (maxState + 1) 2
  signal : Signal (maxState + 1)

def Beeper.program {maxState : Nat} (beeper : Beeper maxState) : Program :=
  ⟨maxState, 1, beeper.table.toMachine⟩

/-- The ordinary arbitrary-size table code erases the event observation. -/
def Beeper.tableCode {maxState : Nat} (beeper : Beeper maxState) : TableCode :=
  TableCode.encode beeper.program

/-- Observe the marked transition or the published designated state exit. -/
def Beeper.beepAt {maxState : Nat} (beeper : Beeper maxState) : Nat → Bool :=
  match beeper.signal with
  | .transition q a => beepOnCell beeper.table.toMachine Machine.initial q a
  | .exit q => BeepingMachine.beepAt ⟨beeper.table.toMachine, q⟩

private def headers {states : Nat} (signal : Signal states) : List String :=
  let start := [s!"#! states {states}", "#! start 0"]
  let tape := ["#! blank 0", "#! head 0"]
  match signal with
  | .transition .. => "#! format beeper-events-v1" :: (start ++ tape)
  | .exit q => "#! format beeper-v1" :: (start ++ [s!"#! beep {q.val}"] ++ tape)

private def flags {states : Nat} (signal : Signal states) (state read : Nat) : List String :=
  match signal with
  | .transition marked bit => [if state == marked.val && read == bit.val then "1" else "0"]
  | .exit _ => []

private def cell {states : Nat} (signal : Signal states) (lines : Array String)
    (state read : Nat) : Option String := do
  let line ← lines[2 * state + read]?
  let q :: a :: w :: move :: target :: event := line.splitOn " " | none
  if q == toString state && a == toString read && event == flags signal state read then
    return s!"{w}:{move}:{target}"
  else none

/-- Import a canonical release packet. Check the fixed headers, ordered binary rows and
exact signal marker. The indexed decoder checks every write, move, and target, with no
terminal target allowed. -/
@[no_expose] def Beeper.parse {maxState : Nat} (signal : Signal (maxState + 1))
    (source : String) : Option (Beeper maxState) := do
  let "" :: reversed := (source.splitOn "\n").reverse | none
  let expected := headers signal
  let lines := reversed.reverse
  let rows := (lines.drop expected.length).toArray
  unless lines.take expected.length == expected && rows.size == 2 * (maxState + 1) do none
  let normalized ← (List.range (maxState + 1)).mapM fun q => do
    return s!"{← cell signal rows q 0} {← cell signal rows q 1}\n"
  let table ← IndexedTable.parse (maxState + 1) 2 none (String.join normalized)
  return ⟨table, signal⟩

/-- Render a total binary table in the canonical release format. -/
@[no_expose] def Beeper.render {maxState : Nat} (beeper : Beeper maxState) : Option String := do
  let code := beeper.tableCode
  let rows ← (List.range (maxState + 1)).flatMapM fun q =>
    [0, 1].mapM fun a => do
      let (write, right, target) ← code.entry q a
      let move := if right then "R" else "L"
      return " ".intercalate
        ([toString q, toString a, toString write, move, toString target] ++ flags beeper.signal q a)
  return "\n".intercalate (headers beeper.signal ++ rows) ++ "\n"

/-- Check the event-preserving quotient from companion states to marked states.
A companion instruction carries the event precisely when its target is the exit state.
Check the zero start, surjectivity, and every write, move and remapped target. -/
def checkQuotient {markedMax companionMax : Nat}
    (marked : Beeper markedMax) (companion : Beeper companionMax)
    (stateMap : Fin (companionMax + 1) → Fin (markedMax + 1)) : Bool :=
  match marked.signal, companion.signal with
  | .transition markedState markedRead, .exit exitState =>
    let states := List.finRange (companionMax + 1)
    stateMap 0 == 0 &&
      (List.finRange (markedMax + 1)).all (fun q => states.any (fun p => stateMap p == q)) &&
      states.all fun q =>
        (List.finRange 2).all fun a =>
          match companion.table.toMachine.transition q a,
              marked.table.toMachine.transition (stateMap q) a with
          | some c, some m =>
            c.write == m.write && decide (c.move = m.move) && stateMap c.target == m.target &&
              (c.target == exitState) == (stateMap q == markedState && a == markedRead)
          | _, _ => false
  | _, _ => false

end Silmaril.Computability.BusyBeaver.Cryptids.External
