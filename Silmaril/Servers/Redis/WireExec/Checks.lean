module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Mathlib.Data.List.Permutation

namespace Silmaril.Servers.Redis.WireExec

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (Action ActionReply)
open WireHistory (Request Slot ofList ofHash ofSet)
open ListArgv (ascii)

private def q := ascii "q"
private def h := ascii "h"
private def s := ascii "s"
private def x := ascii "x"
private def y := ascii "y"
private def a := ascii "a"
private def b := ascii "b"
private def f := ascii "f"
private def v := ascii "v"
private def field : Data.Hash.Field := (f, v)

private def len (key : Bytes) : Request := ofList (.inr (.llen key))
private def multiSlot : Slot := ⟨100, 2, 3⟩
private def queueSlots : List Slot :=
  [⟨101, 4, 5⟩, ⟨102, 6, 7⟩, ⟨103, 8, 9⟩, ⟨104, 10, 11⟩, ⟨105, 12, 13⟩, ⟨106, 14, 15⟩]
private def execSlot : Slot := ⟨107, 16, 19⟩
private def observerSlot : Slot := ⟨200, 17, 20⟩

private def txnBytes : Bytes := ascii ("mUlTi\r\n" ++ "rPush q x\r\n" ++
  "*4\r\n$4\r\nHSET\r\n$1\r\nh\r\n$1\r\nf\r\n$1\r\nv\r\n" ++ "LLEN h\r\n" ++
  "*6\r\n$7\r\nHGETDEL\r\n$1\r\nh\r\n$6\r\nFIELDS\r\n$1\r\n2\r\n$1\r\nf\r\n$1\r\nf\r\n" ++
  "SADD s a b\r\n" ++ "RPUSH q y\r\n" ++ "*1\r\n$4\r\neXeC\r\n")

private def txn : ClientLog := ⟨0, txnBytes, .transaction [] multiSlot queueSlots execSlot []⟩
private def other : ClientLog := ⟨1, ascii "LLEN q\r\n", .commands [observerSlot]⟩

private def batch : Batch :=
  ⟨multiSlot, [
    ⟨101, 0, ofList (.inr (.rpush q x [])), 4, 5⟩,
    ⟨102, 0, ofHash (.inl (.hset h field [])), 6, 7⟩,
    ⟨103, 0, len h, 8, 9⟩,
    ⟨104, 0, ofHash (.inr (.hgetdel h f [f])), 10, 11⟩,
    ⟨105, 0, ofSet (.sadd s a [b]), 12, 13⟩,
    ⟨106, 0, ofList (.inr (.rpush q y [])), 14, 15⟩], execSlot⟩
private def execCall : Invocation Action := batch.call 0
private def observer : Invocation Action := invoke 1 observerSlot (.command (len q))

private def execReplies : List Response :=
  [.ok (.integer 1), .ok (.integer 1), .error .wrongType, .ok (.array [.bulk v, .null]),
    .ok (.integer 2), .ok (.integer 2)]

private def replies (observed : Int) (id : Nat) : FrameReply :=
  match id with
  | 100 => .multiOK
  | 101 | 102 | 103 | 104 | 105 | 106 => .queued
  | 107 => .exec execReplies
  | _ => .command (.ok (.integer observed))

private def history (observed : Int) : Completed Action ActionReply :=
  ⟨[execCall, observer], FrameReply.actionReply ∘ replies observed⟩

private theorem completeFixture (observed : Int) :
    complete [txn, other] (replies observed) = some (history observed) := by cbv

private def afterFirst : Data.Store := Data.Store.empty.write q (some (.list x []))
private def afterHash : Data.Store :=
  afterFirst.write h (some (.hash ⟨[field], by decide, by decide⟩))
private def afterDelete : Data.Store := afterHash.write h none
private def afterSet : Data.Store :=
  afterDelete.write s (some (.memberSet ⟨[a, b], by decide, by decide⟩))
private def ending : Data.Store := afterSet.write q (some (.list x [y]))

private theorem ranBatch :
    Data.TypedExec.atomic Limits.default Data.Store.empty (.exec batch.fifo) (.exec execReplies) ending :=
  ⟨rfl, afterFirst, rfl, afterHash, ⟨_, rfl, rfl, rfl⟩, afterHash, rfl,
    afterDelete, rfl, afterSet, ⟨[], rfl⟩, ending, rfl, rfl⟩

private theorem beforeExec :
    wireReplay Limits.default Data.Store.empty [txn, other] (replies 0) [1, 0]
      (serialLog (history 0).reply [observer, execCall], ending) :=
  (wireReplay_iff Limits.default Data.Store.empty [txn, other] (replies 0)
      [1, 0] (serialLog (history 0).reply [observer, execCall], ending) (completeFixture 0)).mpr
    ⟨[observer, execCall], rfl, rfl, .cons rfl (.cons ranBatch (.nil ending))⟩

private theorem afterExec :
    wireReplay Limits.default Data.Store.empty [txn, other] (replies 2) [0, 0]
      (serialLog (history 2).reply [execCall, observer], ending) :=
  (wireReplay_iff Limits.default Data.Store.empty [txn, other] (replies 2)
      [0, 0] (serialLog (history 2).reply [execCall, observer], ending) (completeFixture 2)).mpr
    ⟨[execCall, observer], rfl, rfl, .cons ranBatch (.cons rfl (.nil ending))⟩

private theorem readPreserves {initial final : Data.Store} {n : Int}
    (h : Data.TypedExec.atomic Limits.default initial observer.command
      (.command (.ok (.integer n))) final) : final = initial := by
  change Data.Lists.step Limits.default initial (.inr (.llen q)) = (.ok (.integer n), final) at h
  simp only [Data.Lists.step, Data.Lists.execute, Bind.bind, Except.bind, Pure.pure] at h
  cases read : Data.Lists.readList initial q <;> simp_all [Except.pure]

-- The partial state after the first push is distinguishable by the reader.
example : Data.AdmissibleHistory.atomic Limits.default afterFirst (len q) (.ok (.integer 1))
    afterFirst := rfl

private theorem noPartial (log : List (State.Op Action ActionReply)) (choices : List Nat) :
    ¬ wireReplay Limits.default Data.Store.empty [txn, other] (replies 1) choices (log, ending) := by
  intro admitted
  obtain ⟨order, decoded, rfl, ran⟩ :=
    (wireReplay_iff Limits.default Data.Store.empty [txn, other] (replies 1)
      choices (log, ending) (completeFixture 1)).mp admitted
  have perm := (Trace.scSchedule_sound decoded).1.2.1
  rcases List.perm_pair.mp perm with rfl | rfl
  · cases ran with
    | cons _ tail =>
      cases tail with
      | cons read done =>
        cases done
        have same := readPreserves read
        rw [← same] at read
        change Data.Lists.step Limits.default ending (.inr (.llen q)) = (.ok (.integer 1), ending)
          at read
        cases read
  · cases ran with
    | cons read _ =>
      change Data.Lists.step Limits.default Data.Store.empty (.inr (.llen q)) =
        (.ok (.integer 1), _) at read
      cases read

example : (batch.occurrences execReplies).map (fun (frame, op) => (frame, op.id)) =
    [(101, 0), (102, 1), (103, 2), (104, 3), (105, 4), (106, 5)] := by cbv

-- A completed EXEC has exactly one handler reply per queued frame.
example : complete [txn, other]
    (fun id => if id = 107 then .exec [] else replies 0 id) = none := by cbv
example : complete [txn, other]
    (fun id => if id = 103 then .command (.error .wrongType) else replies 0 id) = none := by cbv

private def surroundBefore : Slot := ⟨99, 0, 1⟩
private def surroundAfter : Slot := ⟨108, 21, 22⟩

example : decodeClient ⟨0, ascii "LLEN q\r\n" ++ txnBytes ++ ascii "SCARD s\r\n",
    .transaction [surroundBefore] multiSlot queueSlots execSlot [surroundAfter]⟩ =
    some ⟨[invoke 0 surroundBefore (len q)], some batch,
      [invoke 0 surroundAfter (ofSet (.scard s))]⟩ := by cbv

example : decodeClient ⟨0, ascii "MULTI\r\nEXEC\r\n",
    .transaction [] multiSlot [] execSlot []⟩ = some ⟨[], some ⟨multiSlot, [], execSlot⟩, []⟩ :=
  by cbv
example : decodeClient ⟨0, ascii "MULTI\r\nEXEC\r\nLLEN q\r\n",
    .transaction [] multiSlot [] execSlot []⟩ = none := by cbv
example : decodeClient ⟨0, ascii "MULTI\r\nEXEC extra\r\n",
    .transaction [] multiSlot [] execSlot []⟩ = none := by cbv
example : decodeClient ⟨0, ascii "MULTI\r\nMULTI\r\nEXEC\r\n",
    .transaction [] multiSlot [⟨101, 4, 5⟩] execSlot []⟩ = none := by cbv

end Silmaril.Servers.Redis.WireExec
