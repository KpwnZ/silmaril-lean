module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Defs
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

private def referent : Location := (1, 0)
private def auxiliary : Sparse.Place := ⟨(2, 0), 5, 1⟩

private def oldCousin : Sparse.Item :=
  ⟨⟨4, [3], none, .frozen⟩, fun off => if off = 0 then some ⟨.initialized, .frozen⟩ else none⟩

private def input : Sparse.State :=
  ⟨fun l => if l = referent then some (.integer 11)
    else if l = auxiliary.location then some (.integer 37) else none,
    fun b => if b = 1 then some [Allocation.root 3, oldCousin]
      else if b = 2 then some [Allocation.root 5] else none,
    [], 6, 7⟩

private def allocated := Allocation.withCell (initCall input) 3 (.pointer referent 3)
private def retagged := retag allocated referent 3 7
private def tables := installReadF (fun _ => none) auxiliary

#guard ((tables "f").map fun fn =>
  match fn.apply (.val []) with
  | .letE (some binder) (.copy (.place p)) (.var result) =>
    binder == result && p.location == auxiliary.location && p.tag == auxiliary.tag && p.size == 1
  | _ => false) == some true
#guard (retagged.bind fun s => s.copy auxiliary).map Prod.fst == some [.integer 37]
#guard (retagged.bind fun s => s.copy auxiliary).map (fun (_, s) => s.calls) == some [7]
#guard (retagged.bind fun s => (s.copy auxiliary).bind (fun (_, after) => after.blocks 1)).map
  (List.map fun i => (i.info.path, i.info.protector, i.effective 0)) ==
  some [([3], none, ⟨.initialized, .active⟩),
    ([3, 7], some ⟨7, .strong⟩, ⟨.initialized, .reserved false⟩),
    ([3, 4], none, ⟨.initialized, .frozen⟩)]

-- The concrete aliased reader loads and returns 37 in the combined runtime.
private def readerState : Sparse.State :=
  { allocated with
    blocks := replaceBlock allocated.blocks 1
      [Allocation.root 3, reservedChild [3] 7 7 0, oldCousin]
    nextTag := 8 }
private def readerRest := OpenCall.afterF (Allocation.cell input 3) 7 (.val []) false

example (n : Nat) (rank : n < 4) :
    Prefix tables 1 (.inl (Read.readerExpr auxiliary (.val []) readerRest (.integer 37) (n + 1)), readerState)
      (.inl (Read.readerExpr auxiliary (.val []) readerRest (.integer 37) n), readerState) := by
  refine Read.reader_step (program := fun _ => none) rank rfl rfl (by rfl) ?_
  apply Callee.Read.blocks_read_of_fixed_write (tree := [Allocation.root 5]) rfl (by rfl)
  let entries : Sparse.Entries := fun k =>
    if k ∈ auxiliary.offsets then
      ProtectedWrite.writeAt readerState.calls [5] (Allocation.root 5) k
    else (Allocation.root 5).entries k
  have entriesEq : entries = (Allocation.root 5).entries := by
    funext off
    by_cases h : off = 0
    · subst off
      rfl
    · have outside : off ∉ auxiliary.offsets := by
        simpa [auxiliary, Sparse.Place.offsets, List.range_succ] using h
      simp [entries, outside]
  have itemWrite : ProtectedWrite.write [Allocation.root 5] readerState.calls auxiliary =
      some [{ Allocation.root 5 with entries := entries }] := by
    rfl
  simpa only [entriesEq] using itemWrite

-- Reading through the incoming root conflicts the newly protected writer.
private def incomingCopy := retagged.bind fun s => (s.copy ⟨referent, 3, 1⟩).map Prod.snd

#guard (incomingCopy.bind fun s => (s.blocks 1).bind (·[1]?)).map (fun i => i.effective 0) ==
  some ⟨.initialized, .reserved true⟩
#guard (incomingCopy.bind fun s => (s.blocks 1).bind fun tree =>
  ProtectedWrite.write tree s.calls ⟨referent, 7, 1⟩).isNone

-- On the activation path without that incoming-root read, the writer
-- becomes Active and the same foreign read is rejected by the live call.
private def active := retagged.bind fun s =>
  ((s.blocks 1).bind fun tree => ProtectedWrite.write tree s.calls ⟨referent, 7, 1⟩).map
    fun next => { s with blocks := replaceBlock s.blocks 1 next }

#guard active.isSome
#guard (active.bind fun s => s.copy ⟨referent, 3, 1⟩).isNone

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
