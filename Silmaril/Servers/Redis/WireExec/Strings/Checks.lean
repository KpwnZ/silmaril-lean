module

public import Silmaril.Servers.Redis.WireExec.Strings.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import all Silmaril.Servers.Redis.Data.Strings.Defs
import Silmaril.Servers.Redis.WireExec.Strings.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Mathlib.Data.List.Permutation

namespace Silmaril.Servers.Redis.WireExec.Strings

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply)
open WireHistory (Slot ofList ofHash ofSet)
open ListArgv (ascii)

private def key : Bytes := [0x6b, 0, 0xff]
private def intermediate : Bytes := [0, 0xff, 0x0d, 0x0a]
private def finished := ascii "done"
private def q := ascii "q"
private def h := ascii "h"
private def s := ascii "s"
private def a := ascii "a"
private def b := ascii "b"
private def x := ascii "x"
private def y := ascii "y"
private def fieldA : Data.Hash.Field := (a, x)
private def fieldB : Data.Hash.Field := (b, y)

private def keyArg := ascii "$3\r\n" ++ key ++ ascii "\r\n"
private def valueArg := ascii "$4\r\n" ++ intermediate ++ ascii "\r\n"
private def queuedBytes : Bytes := ascii "*4\r\n$3\r\nSET\r\n" ++ keyArg ++ valueArg ++
  ascii "$2\r\nNX\r\n*2\r\n$4\r\nLLEN\r\n" ++ keyArg ++
  ascii ("RPUSH q x\r\nHSET h a x b y\r\nHGETALL h\r\n" ++
    "HGETDEL h FIELDS 2 a a\r\nSADD s a b\r\nSPOP s 1\r\n*3\r\n$6\r\nGETSET\r\n") ++
  keyArg ++ ascii "$4\r\ndone\r\n"
private def multiBytes := ascii "mUlTi\r\n"
private def execBytes := ascii "*1\r\n$4\r\neXeC\r\n"
private def readBytes := ascii "*2\r\n$5\r\nGETEX\r\n" ++ keyArg

private def multiSlot : Slot := ⟨100, 0, 1⟩
private def queueSlots : List Slot :=
  [⟨101, 2, 3⟩, ⟨102, 4, 5⟩, ⟨103, 6, 7⟩, ⟨104, 8, 9⟩, ⟨105, 10, 11⟩,
   ⟨106, 12, 13⟩, ⟨107, 14, 15⟩, ⟨108, 16, 17⟩, ⟨109, 18, 19⟩]
private def execSlot : Slot := ⟨110, 20, 22⟩
private def observerSlot : Slot := ⟨200, 21, 23⟩

private def txn : ClientLog :=
  ⟨0, multiBytes ++ queuedBytes ++ execBytes, .transaction [] multiSlot queueSlots execSlot []⟩
private def other : ClientLog := ⟨1, readBytes, .commands [observerSlot]⟩
private def clients := [txn, other]

private def batch : Batch :=
  ⟨multiSlot, [
    ⟨101, 0, .inr (.set key intermediate (.condition .nx)), 2, 3⟩,
    ⟨102, 0, .inl (ofList (.inr (.llen key))), 4, 5⟩,
    ⟨103, 0, .inl (ofList (.inr (.rpush q x []))), 6, 7⟩,
    ⟨104, 0, .inl (ofHash (.inl (.hset h fieldA [fieldB]))), 8, 9⟩,
    ⟨105, 0, .inl (ofHash (.inl (.hgetall h))), 10, 11⟩,
    ⟨106, 0, .inl (ofHash (.inr (.hgetdel h a [a]))), 12, 13⟩,
    ⟨107, 0, .inl (ofSet (.sadd s a [b])), 14, 15⟩,
    ⟨108, 0, .inl (ofSet (.spop s (some 1))), 16, 17⟩,
    ⟨109, 0, .inr (.getset key finished), 18, 19⟩], execSlot⟩
private def execCall : Invocation Action := batch.call 0
private def observer : Invocation Action := invoke 1 observerSlot (.command (.inr (.getex key)))

private def hashOrder (reverseHash : Bool) : List Data.Hash.Field :=
  if reverseHash then [fieldA, fieldB] else [fieldB, fieldA]
private def sample (chooseB : Bool) : Bytes := if chooseB then b else a

private def execReplies (reverseHash chooseB : Bool) : List Response :=
  [.ok .ok, .error .wrongType, .ok (.integer 1), .ok (.integer 2),
    .ok (Data.Hash.Projection.pairs.reply (hashOrder reverseHash)),
    .ok (.array [.bulk x, .null]), .ok (.integer 2), .ok (.array [.bulk (sample chooseB)]),
    .ok (.bulk intermediate)]

private def replies (read : Data.Reply) (reverseHash chooseB : Bool) (id : Nat) : FrameReply :=
  if id = multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id = execSlot.id then .exec (execReplies reverseHash chooseB)
  else .command (.ok read)

private def history (read : Data.Reply) (reverseHash chooseB : Bool) : Completed Action ActionReply :=
  ⟨[execCall, observer], FrameReply.actionReply ∘ replies read reverseHash chooseB⟩

private theorem completed (read : Data.Reply) (reverseHash chooseB : Bool) :
    complete clients (replies read reverseHash chooseB) = some (history read reverseHash chooseB) := by
  cbv

private def afterString : Data.Store := Data.Store.empty.setString key intermediate
private def afterList : Data.Store := afterString.write q (some (.list x []))
private def afterHash : Data.Store :=
  afterList.write h (some (.hash ⟨[fieldB, fieldA], by decide, by decide⟩))
private def afterDelete : Data.Store := afterHash.write h (some (.hash ⟨[fieldB], by decide, by decide⟩))
private def afterAdd : Data.Store := afterDelete.write s (some (.memberSet ⟨[a, b], by decide, by decide⟩))
private def afterPop (chooseB : Bool) : Data.Store :=
  afterAdd.write s (some (.memberSet ⟨[sample (!chooseB)], by simp, by simp⟩))
private def ending (chooseB : Bool) : Data.Store := (afterPop chooseB).setString key finished

private theorem ranBatch (reverseHash chooseB : Bool) :
    atomic Limits.default Data.Store.empty (.exec batch.fifo) (.exec (execReplies reverseHash chooseB))
      (ending chooseB) := by
  refine ⟨rfl, afterString, rfl, afterString, rfl, afterList, rfl,
    afterHash, ⟨_, rfl, rfl, rfl⟩, afterHash, ⟨_, rfl, ⟨hashOrder reverseHash, ?_, rfl⟩, rfl⟩,
    afterDelete, rfl, afterAdd, ⟨[], rfl⟩, afterPop chooseB, ⟨[sample chooseB], ?_⟩,
    ending chooseB, ?_, rfl⟩
  · cases reverseHash
    · exact .refl _
    · exact .swap _ _ []
  · cases chooseB <;> rfl
  · cases chooseB <;> rfl

private def observerReply (after : Bool) : Data.Reply := if after then .bulk finished else .null
private def schedule (after : Bool) : List Nat := if after then [0, 0] else [1, 0]
private def order (after : Bool) : History Action :=
  if after then [execCall, observer] else [observer, execCall]

/-- Both outer schedules are possible for each concrete hash order and each set sample. -/
theorem twoClient (after reverseHash chooseB : Bool) :
    wireReplay Limits.default Data.Store.empty clients (replies (observerReply after) reverseHash chooseB)
      (schedule after)
      (serialLog (history (observerReply after) reverseHash chooseB).reply (order after),
        ending chooseB) := by
  apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
  cases after
  · exact ⟨_, rfl, rfl, .cons rfl (.cons (ranBatch ..) (.nil _))⟩
  · refine ⟨_, rfl, rfl, .cons (ranBatch ..) (.cons ?_ (.nil _))⟩
    cases chooseB <;> rfl

-- The observer distinguishes the store immediately after the first write.
example : WireHistory.Strings.atomic Limits.default afterString (.inr (.getex key))
    (.ok (.bulk intermediate)) afterString := rfl

private theorem legalLast {Req : Type} {step : State.Atomic Data.Store Req Response}
    {initial final : Data.Store} (front : List (State.Op Req Response)) (last : State.Op Req Response)
    (ran : State.Legal step initial (front ++ [last]) final) :
    ∃ before, step before last.req last.resp final := by
  induction front generalizing initial with
  | nil =>
    obtain ⟨next, stepped, same⟩ := ran
    exact ⟨initial, same ▸ stepped⟩
  | cons _ tail ih =>
    obtain ⟨_, _, rest⟩ := ran
    exact ih rest

private theorem batchFinal {reverseHash chooseB : Bool} {initial final : Data.Store}
    (ran : atomic Limits.default initial (.exec batch.fifo) (.exec (execReplies reverseHash chooseB))
      final) : final key = some (.string finished) := by
  obtain ⟨_, steps⟩ := ran
  let log := Data.TypedExec.batchLog batch.fifo (execReplies reverseHash chooseB)
  obtain ⟨before, last⟩ := legalLast log.dropLast ⟨8, .inr (.getset key finished),
    .ok (.bulk intermediate)⟩ steps
  change Data.Strings.step before (.getset key finished) = (.ok (.bulk intermediate), final) at last
  cases read : before.getString key <;>
    simp only [Data.Strings.step, Data.Strings.execute, read, bind, Except.bind, pure,
      Except.pure, Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at last
  obtain ⟨_, rfl⟩ := last
  simp [Data.Store.setString, Data.Store.write]

/-- The partial string value is excluded for every schedule, reply choice and final store. -/
theorem noPartial (reverseHash chooseB : Bool) (choices : List Nat)
    (log : List (State.Op Action ActionReply)) (final : Data.Store) :
    ¬ wireReplay Limits.default Data.Store.empty clients (replies (.bulk intermediate) reverseHash chooseB)
      choices (log, final) := by
  intro replayed
  obtain ⟨ordered, scheduled, rfl, ran⟩ :=
    (wireReplay_iff _ _ _ _ _ _ (completed ..)).mp replayed
  have perm := (Trace.scSchedule_sound scheduled).1.2.1
  rcases List.perm_pair.mp perm with rfl | rfl
  · cases ran with
    | cons ranExec tail =>
      cases tail with
      | cons seen _ =>
        have wrote := batchFinal ranExec
        change Data.Strings.step _ (.getex key) = (.ok (.bulk intermediate), _) at seen
        simp [Data.Strings.step, Data.Strings.execute, Data.Store.getString, wrote,
          Data.Strings.oldReply] at seen
        cases seen.1
  · cases ran with
    | cons seen _ =>
      change Data.Strings.step Data.Store.empty (.getex key) = (.ok (.bulk intermediate), _) at seen
      cases seen

example (reverseHash chooseB : Bool) :
    ((batch.occurrences (execReplies reverseHash chooseB)).map fun (frame, op) => (frame, op.id)) =
    [(101, 0), (102, 1), (103, 2), (104, 3), (105, 4), (106, 5), (107, 6), (108, 7), (109, 8)] := by
  cbv

example : ending false ≠ ending true := by
  intro equal
  cases congrFun equal s

example : decodeClient ⟨0, readBytes ++ txn.bytes ++ readBytes,
    .transaction [⟨99, 0, 1⟩] multiSlot queueSlots execSlot [⟨111, 24, 25⟩]⟩ =
    some ⟨[invoke 0 ⟨99, 0, 1⟩ (.inr (.getex key))], some batch,
      [invoke 0 ⟨111, 24, 25⟩ (.inr (.getex key))]⟩ := by cbv

-- The original clean EXEC entry point keeps its original admission surface.
example : WireExec.decodeClient txn = none := by cbv

-- A rejected string form cannot be queued in a clean log.
example : decodeClient ⟨0, ascii "MULTI\r\nINCR\r\nEXEC\r\n",
    .transaction [] multiSlot [⟨101, 2, 3⟩] execSlot []⟩ = none := by cbv

/-- Raw request groups for the empirical comparison, split at the two-client boundary. -/
public def probeFrames : List (Bytes × List Nat) :=
  [(multiBytes ++ queuedBytes, multiSlot.id :: queueSlots.map Slot.id),
   (execBytes, [execSlot.id]), (readBytes, [observerSlot.id])]

/-- The checked alternatives projected to the keys read by the Redis probe. -/
public def probeOutcomes (after : Bool) : List (List FrameReply × List (Bytes × Option Data.Value)) :=
  [false, true].flatMap fun reverseHash => [false, true].map fun chooseB =>
    ((multiSlot.id :: queueSlots.map Slot.id ++ [execSlot.id, observerSlot.id]).map
      (replies (observerReply after) reverseHash chooseB),
     [key, q, h, s].map fun k => (k, ending chooseB k))

end Silmaril.Servers.Redis.WireExec.Strings
