module

import Silmaril.Computability.BusyBeaver.Cryptids.External.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.External.Defs

open Silmaril.Computability.BusyBeaver.Cryptids.External

public def main (args : List String) : IO Unit := do
  let [markedPath, companionPath, count, markedState, mergedState] := args |
    throw (IO.userError "expected MARKED COMPANION STATE_COUNT MARKED_STATE MERGED_STATE")
  let some (maxState, q, merged) := do
    let states ← count.toNat?
    let q ← markedState.toNat?
    let merged ← mergedState.toNat?
    if states ≥ 2 then some (states - 1, q, merged) else none |
    throw (IO.userError "invalid state count or event index")
  if mergeBounds : 1 ≤ maxState ∧ 1 < merged ∧ merged ≤ maxState + 1 then
    let some markedState := if h : q < maxState + 1 then some (⟨q, h⟩ : Fin (maxState + 1)) else none |
      throw (IO.userError "marked state out of bounds")
    let markedSource ← IO.FS.readFile markedPath
    let companionSource ← IO.FS.readFile companionPath
    let some marked := Beeper.parse (.transition markedState 1) markedSource |
      throw (IO.userError s!"invalid marked table: {markedPath}")
    let some companion := Beeper.parse (maxState := maxState + 1) (.exit 1) companionSource |
      throw (IO.userError s!"invalid companion table: {companionPath}")
    unless marked.render == some markedSource && companion.render == some companionSource do
      throw (IO.userError "decoded table differs on round trip")
    let stateMap (p : Fin ((maxState + 1) + 1)) : Fin (maxState + 1) :=
      ⟨if p.val = merged then 1 else if p.val < merged then p.val else p.val - 1, by
        have := p.isLt
        split <;> (try split) <;> omega⟩
    unless checkQuotient marked companion stateMap do
      throw (IO.userError "companion quotient differs")
    IO.println s!"Lean decoded and round-tripped {maxState + 1} marked and {maxState + 2} companion states"
    IO.println s!"Lean checked all {2 * (maxState + 2)} companion quotient cells"
  else
    throw (IO.userError "invalid quotient merge")
