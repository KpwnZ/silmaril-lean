module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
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

private theorem aux_fixed :
    ProtectedWrite.write [Allocation.root 5] readerState.calls auxiliary = some [Allocation.root 5] := by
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
example (n : Nat) (rank : n < 4) :
    Prefix tables 1 (.inl (Read.readerExpr auxiliary (.val []) readerRest (.integer 37) (n + 1)), readerState)
      (.inl (Read.readerExpr auxiliary (.val []) readerRest (.integer 37) n), readerState) := by
  refine Read.reader_step (program := fun _ => none) rank rfl rfl (by rfl) ?_
  apply Callee.Read.blocks_read_of_fixed_write (tree := [Allocation.root 5]) rfl (by rfl)
  exact aux_fixed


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

-- The two readers use different allocations. After activation g sees only its
-- public byte while the source's protected referent still holds the private 10.
private def gPlace : Sparse.Place := ⟨(3, 0), 2, 1⟩

private def gInput : Sparse.State :=
  { input with
    heap := fun loc => if loc = gPlace.location then some (.integer 53) else input.heap loc
    blocks := replaceBlock input.blocks gPlace.location.1 [Allocation.root 2] }

private def gAllocated := Allocation.withCell (initCall gInput) 4 (.pointer referent 7)

private def gReserved : Sparse.State :=
  { gAllocated with
    blocks := replaceBlock gAllocated.blocks 1
      [Allocation.root 3, reservedChild [3] 7 7 0, oldCousin]
    nextTag := 8 }

private def gActive := Activation.activatedCousinState gReserved referent 3 7 10
private def gRest := OpenCall.afterG (Allocation.cell gInput 4) 7 false
private def twoReaders := Read.installReaders (fun _ => none) auxiliary gPlace

#guard (gActive.copy auxiliary).map Prod.fst == some [.integer 37]
#guard (gActive.copy gPlace).map Prod.fst == some [.integer 53]
#guard gActive.heap referent == some (.integer 10)
#guard gActive.heap (4, 0) == some (.pointer referent 7)
#guard gActive.calls == [7]
#guard (gActive.blocks 1).map (List.map fun i => (i.info.path, i.info.protector, i.effective 0)) ==
  some [([3], none, ⟨.initialized, .active⟩),
    ([3, 7], some ⟨7, .strong⟩, ⟨.initialized, .active⟩),
    ([3, 4], none, ⟨.initialized, .disabled⟩)]

private theorem g_fixed :
    ProtectedWrite.write [Allocation.root 2] gActive.calls gPlace = some [Allocation.root 2] := by
  let entries : Sparse.Entries := fun k =>
    if k ∈ gPlace.offsets then ProtectedWrite.writeAt gActive.calls [2] (Allocation.root 2) k
    else (Allocation.root 2).entries k
  have entriesEq : entries = (Allocation.root 2).entries := by
    funext off
    by_cases h : off = 0
    · subst off
      rfl
    · have outside : off ∉ gPlace.offsets := by
        simpa [gPlace, Sparse.Place.offsets, List.range_succ] using h
      simp [entries, outside]
  have write : ProtectedWrite.write [Allocation.root 2] gActive.calls gPlace =
      some [{ Allocation.root 2 with entries := entries }] := by
    rfl
  simpa only [entriesEq] using write

example (n : Nat) (rank : n < 4) :
    Prefix twoReaders 1 (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) (n + 1)), gActive)
      (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) n), gActive) := by
  refine Read.named_reader_step (by rfl) rank rfl rfl (by rfl) ?_
  apply Callee.Read.blocks_read_of_fixed_write (tree := [Allocation.root 2]) rfl (by rfl)
  exact g_fixed

-- A fixed peer runs between the activation and g. Its store changes the old
-- f byte. Dispatch and Copy at slot zero still consume the separate g byte.
private def mixedPool : Pool := Entry.Interleaved.FinitePools.pool
  (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) 4), gActive)
  [.inl (OpenCall.seq (Callee.store auxiliary (.integer 91)) (.val []))]

private def afterPeer := OpenCall.overwrite gActive auxiliary.location (.integer 91)

private theorem mixed_code : Read.FinitePoolCode mixedPool := by
  intro i e lookup
  cases i with
  | zero =>
    cases lookup
    exact ⟨⟨Or.inr rfl, rfl⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
  | succ i =>
    cases i with
    | zero => cases lookup; exact ⟨⟨trivial, trivial⟩, trivial⟩
    | succ i => simp [mixedPool, Entry.Interleaved.FinitePools.pool] at lookup

private theorem g_step_after_peer (n : Nat) (rank : n < 4) :
    Step twoReaders afterPeer (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) (n + 1))
      (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) n)) afterPeer := by
  have access : afterPeer.blocks.read afterPeer.calls gPlace = some afterPeer.blocks :=
    Callee.Read.blocks_read_of_fixed_write (tree := [Allocation.root 2]) rfl (by rfl) g_fixed
  have certified : Prefix twoReaders 1
      (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) (n + 1)), afterPeer)
      (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) n), afterPeer) :=
    Read.named_reader_step (by rfl) rank rfl rfl (by rfl) access
  cases certified with
  | advance first _ tail => cases tail; exact first

example :
    ∃ last, Concurrent.PoolSteps (Step twoReaders) mixedPool [1, 0, 0] last ∧
      last.threads[0]? = some (.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) 2)) ∧
      last.state.heap auxiliary.location = some (.integer 91) ∧ Read.poolRank last = 11 := by
  have permit : PhaseScheduler.Peer.Permit auxiliary gActive :=
    ⟨rfl, ⟨.integer 37, by rfl⟩, ⟨[Allocation.root 5], by rfl, aux_fixed⟩⟩
  have peer := PhaseScheduler.Peer.store_step (program := twoReaders) (.integer 91) (.val []) permit
  let after : Pool := { mixedPool with
    threads := [.inl (Read.namedReaderExpr "g" gPlace (.val []) gRest (.integer 53) 2),
      .inl (OpenCall.seq (.val [.poison]) (.val []))]
    state := afterPeer }
  have run : Concurrent.PoolSteps (Step twoReaders) mixedPool [1, 0, 0] after :=
    .cons (.run rfl ((activation_step_iff ⟨_, _, peer⟩).mpr peer))
      (.cons (.run rfl (g_step_after_peer 3 (by decide)))
        (.cons (.run rfl (g_step_after_peer 2 (by decide))) .refl))
  have rank := (Read.finite_pool_run (Read.installed_tables (fun _ => none) auxiliary gPlace)
    mixed_code run).2
  change Read.poolRank after + 3 = 14 at rank
  exact ⟨after, run, rfl, by rfl, by omega⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
