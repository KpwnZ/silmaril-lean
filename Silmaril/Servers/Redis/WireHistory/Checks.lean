module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Trace.Thms

namespace Silmaril.Servers.Redis.WireHistory

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome serialLog)
open ListArgv (ascii)

private def queue : Bytes := ascii "q"
private def hash : Bytes := ascii "h"
private def setKey : Bytes := ascii "s"
private def a : Bytes := ascii "a"
private def b : Bytes := ascii "b"
private def x : Bytes := ascii "x"
private def y : Bytes := ascii "y"
private def fieldA : Data.Hash.Field := (a, x)
private def fieldB : Data.Hash.Field := (b, y)

private def push : Invocation Request :=
  ⟨10, 0, ofList (.inr (.rpush queue x [])), 0, 8⟩
private def hset : Invocation Request :=
  ⟨11, 0, ofHash (.inl (.hset hash fieldA [fieldB])), 2, 9⟩
private def hgetall : Invocation Request :=
  ⟨12, 0, ofHash (.inl (.hgetall hash)), 4, 10⟩
private def hgetdel : Invocation Request :=
  ⟨13, 0, ofHash (.inr (.hgetdel hash a [a])), 6, 11⟩
private def sadd : Invocation Request :=
  ⟨20, 1, ofSet (.sadd setKey a [b]), 1, 7⟩
private def spop : Invocation Request :=
  ⟨21, 1, ofSet (.spop setKey (some 2)), 3, 12⟩

private def clientA : ClientLog :=
  ⟨0, ascii ("rPuSh q x\r\n" ++
    "*6\r\n$4\r\nHSET\r\n$1\r\nh\r\n$1\r\na\r\n$1\r\nx\r\n$1\r\nb\r\n$1\r\ny\r\n" ++
    "HGETALL h\r\n" ++ "*6\r\n$7\r\nHGETDEL\r\n$1\r\nh\r\n$6\r\nFIELDS\r\n$1\r\n2\r\n$1\r\na\r\n$1\r\na\r\n"),
    [⟨10, 0, 8⟩, ⟨11, 2, 9⟩, ⟨12, 4, 10⟩, ⟨13, 6, 11⟩]⟩

private def clientB : ClientLog :=
  ⟨1, ascii ("SADD s a b\r\n" ++ "*3\r\n$4\r\nSPOP\r\n$1\r\ns\r\n$1\r\n2\r\n"),
    [⟨20, 1, 7⟩, ⟨21, 3, 12⟩]⟩

private def calls : History Request := [push, hset, hgetall, hgetdel, sadd, spop]
private def order : History Request := [push, sadd, hset, hgetall, hgetdel, spop]

private def afterPush : Data.Store := Data.Store.empty.write queue (some (.list x []))
private def afterAdd : Data.Store :=
  afterPush.write setKey (some (.memberSet ⟨[a, b], by decide, by decide⟩))
private def beforeDelete : Data.Store :=
  afterAdd.write hash (some (.hash ⟨[fieldB, fieldA], by decide, by decide⟩))
private def afterDelete : Data.Store :=
  beforeDelete.write hash (some (.hash ⟨[fieldB], by decide, by decide⟩))
private def final : Data.Store := afterDelete.write setKey none

private def hashOrder (reverse : Bool) : List Data.Hash.Field :=
  if reverse then [fieldA, fieldB] else [fieldB, fieldA]

private def popOrder (reverse : Bool) : List Bytes :=
  if reverse then [b, a] else [a, b]

private def replies (reverseHash reversePop : Bool) (id : Nat) : Response :=
  .ok (match id with
    | 10 => .integer 1
    | 11 | 20 => .integer 2
    | 12 => Data.Hash.Projection.pairs.reply (hashOrder reverseHash)
    | 13 => .array [.bulk x, .null]
    | 21 => .array ((popOrder reversePop).map Data.Reply.bulk)
    | _ => .null)

private theorem dispatched (reply : Nat → Response) :
    complete [clientA, clientB] reply = some (⟨calls, reply⟩ : Completed Request Response) := by cbv

private theorem mixed (reverseHash reversePop : Bool) :
    wireReplay Limits.default Data.Store.empty [clientA, clientB] (replies reverseHash reversePop)
      [0, 3, 0, 0, 0, 0] (serialLog (replies reverseHash reversePop) order, final) := by
  refine ⟨⟨calls, _⟩, dispatched _, order, rfl, rfl,
    .cons (q' := afterPush) ?_ (.cons (q' := afterAdd) ?_
      (.cons (q' := beforeDelete) ?_ (.cons (q' := beforeDelete) ?_
        (.cons (q' := afterDelete) ?_ (.cons ?_ (.nil final))))))⟩
  · exact ⟨[], .ok (.exact (.integer 1)), rfl, rfl⟩
  · exact ⟨[], .ok (.exact (.integer 2)), by cbv, rfl⟩
  · exact ⟨[], .ok (.exact (.integer 2)), by cbv, rfl⟩
  · refine ⟨[], .ok (.permutation [fieldB, fieldA] .pairs), by cbv, hashOrder reverseHash, ?_, rfl⟩
    cases reverseHash
    · exact .refl _
    · exact .swap _ _ []
  · exact ⟨[], .ok (.exact (.array [.bulk x, .null])), by cbv, rfl⟩
  · refine ⟨popOrder reversePop, .ok (.exact (.array ((popOrder reversePop).map Data.Reply.bulk))), ?_, rfl⟩
    cases reversePop <;> rfl

example (reverseHash reversePop : Bool) :
    Data.AdmissibleHistory.admissible (Data.AdmissibleHistory.atomic Limits.default)
      Data.Store.empty ⟨calls, replies reverseHash reversePop⟩
      (serialLog (replies reverseHash reversePop) order, final) :=
  (wireOutcomes_iff _ _ _ _ _ (dispatched _)).mp ⟨_, mixed reverseHash reversePop⟩

example : serialLog (replies false false) order ≠ serialLog (replies true true) order := by
  intro same
  cases congrArg (fun log => (log[5]?.map State.Op.resp)) same

example : final queue = some (.list x []) ∧ final hash =
    some (.hash ⟨[fieldB], by decide, by decide⟩) ∧ final setKey = none :=
  ⟨rfl, rfl, rfl⟩

-- Client B's pop cannot jump ahead of its own add, regardless of client A.
example : Trace.scSchedule? calls [5, 0, 0, 0, 0, 0] = none := rfl

-- Reversing the metadata for two frames would invert the client's byte order.
example : (complete [clientA, { clientB with slots := clientB.slots.reverse }]
    (replies false false)).isNone = true := by cbv

private def dupReply : Response := .ok (.array [.bulk a, .bulk a])

private theorem pop_ne_duplicate (store next : Data.Store) (choice : List Bytes) :
    Data.Sets.stepWith store (.spop setKey (some 2)) choice ≠ some (dupReply, next) := by
  intro stepped
  cases read : Data.Sets.Internal.readMembers store setKey with
  | error reason =>
    simp [Data.Sets.stepWith, Data.Sets.Internal.execute, read, dupReply, bind, Except.bind] at stepped
  | ok members =>
    simp [Data.Sets.stepWith, Data.Sets.Internal.execute, read, bind, Except.bind, pure, Except.pure]
      at stepped
    unfold Data.Sets.Internal.sample at stepped
    split at stepped
    · rename_i admitted
      obtain ⟨observed, value, response⟩ := stepped
      simp [dupReply] at response
      subst observed
      have ordered : choice.map Data.Reply.bulk = [.bulk a, .bulk a] := by
        simp at value
        exact value.1
      have choices : choice = [a, a] :=
        (List.map_injective_iff.mpr (fun _ _ same => Data.Reply.bulk.inj same)) ordered
      subst choice
      exact (by decide : ¬ ((2 : Int) < 0 ∨ [a, a].Nodup)) admitted.2.2
    · simp at stepped

private theorem run_contains_step {initial ending : Data.Store}
    {ops : Servers.History (State.sig Request Response)} {req : Request} {reply : Response}
    (run : (observedStep Limits.default).machine.Run initial ops ending)
    (member : (req, reply) ∈ ops) :
    ∃ before after, observedStep Limits.default before req reply after := by
  induction run with
  | nil => simp at member
  | cons step _ ih =>
    rcases List.mem_cons.mp member with equal | tail
    · cases equal
      exact ⟨_, _, step⟩
    · exact ih tail

private def impossible (id : Nat) : Response :=
  if id = 21 then dupReply else replies false false id

-- The duplicate pop cannot be explained by any schedule or ending store.
example (outcome : Outcome Request Response) :
    ¬ ∃ choices, wireReplay Limits.default Data.Store.empty [clientA, clientB] impossible choices outcome := by
  rintro ⟨choices, history, decoded, scheduled, schedule, logged, run⟩
  have same := Option.some.inj ((dispatched impossible).symm.trans decoded)
  subst history
  have listed : spop ∈ scheduled :=
    (Trace.scSchedule_sound schedule).1.2.1.mem_iff.mpr (by simp [calls])
  have popped : (spop.command, dupReply) ∈ State.opsHistory outcome.1 := by
    rw [← logged]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨spop, listed, rfl⟩, rfl⟩
  obtain ⟨before, after, handled⟩ := run_contains_step run popped
  rw [observedStep_eq] at handled
  obtain ⟨choice, accepted⟩ := handled
  exact pop_ne_duplicate before after choice accepted

private def suffix : Bytes := ascii "LLEN q\r\n"

example : driveFrameWith Limits.default afterPush 0 (ascii "PING\r\n" ++ suffix) [] =
    some (.ok (.rejected .unsupportedCommand, suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0 (ascii "LPOP q bad\r\n" ++ suffix) [] =
    some (.ok (.rejected (.list (.invalidInteger .popCount)), suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0
    (ascii "HSETEX h EX 1 FIELDS 1 a x\r\n" ++ suffix) [] =
    some (.ok (.rejected (.hash (.unsupportedForm .hsetex)), suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0 (ascii "SPOP s -1\r\n" ++ suffix) [] =
    some (.ok (.rejected (.set (.outOfRange .popCount)), suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0 (ascii " \r\n" ++ suffix) [] =
    some (.ok (.rejected .missingCommand, suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0 (ascii "*2\r\n$4\r\nLLEN\r\n") [] =
    some (.error (.incomplete, ascii "*2\r\n$4\r\nLLEN\r\n"), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0 (ascii "\"LLEN\"x\r\n" ++ suffix) [] =
    some (.error (.invalid, ascii "\"LLEN\"x\r\n" ++ suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterPush 0 (ascii "HGET q a\r\n" ++ suffix) [] =
    some (.ok (.executed ⟨0, ofHash (.inl (.hget queue a)), .error .wrongType⟩, suffix), afterPush) := by cbv

example : driveFrameWith Limits.default afterAdd 0 (ascii "SPOP s 2\r\n" ++ suffix) [a, a] =
    none := by cbv

end Silmaril.Servers.Redis.WireHistory
