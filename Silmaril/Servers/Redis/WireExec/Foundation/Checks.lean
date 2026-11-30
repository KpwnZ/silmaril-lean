module

public import Silmaril.Servers.Redis.WireExec.Foundation.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Strings.Defs
import Silmaril.Servers.Redis.WireExec.Foundation.Thms
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireExec.Strings.Defs
import Silmaril.Servers.Redis.WireHistory.Foundation.Thms
import Silmaril.Servers.Redis.Trace.Thms

namespace Silmaril.Servers.Redis.WireExec.Foundation

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot ofList ofHash ofSet)
open WireHistory.Foundation (ofFoundation)
open ListArgv (ascii)

private def key : Bytes := [0, 0xff]
private def binary : Bytes := [0, 0xff, 0x0d, 0x0a]
private def appended := binary ++ ascii "!"
private def padded := appended ++ [0, 0x5a]
private def b := ascii "b"
private def c := ascii "c"
private def h := ascii "h"
private def s := ascii "s"
private def x := ascii "x"
private def f := ascii "f"
private def first := ascii "first"
private def keyword := ascii "GET"
private def finished := ascii "done"
private def missing := ascii "missing"

private def keyArg := ascii "$2\r\n" ++ key ++ ascii "\r\n"

private structure FixtureCall where
  bytes : Bytes
  request : Request
  reply : Response

private def operations : List FixtureCall :=
  [⟨ascii "LPUSH \"\\x00\\xff\" x\r\n", .inl (ofList (.inl (.lpush key x []))), .ok (.integer 1)⟩,
   ⟨ascii "*2\r\n$3\r\nGET\r\n" ++ keyArg, ofFoundation (.get key), .error .wrongType⟩,
   ⟨ascii "GETRANGE \"\\x00\\xff\" 9223372036854775808 0\r\n",
     ofFoundation (.getrange key 9223372036854775808 0), .error .invalidInteger⟩,
   ⟨ascii "MGET \"\\x00\\xff\" missing \"\\x00\\xff\"\r\n", ofFoundation (.mget key [missing, key]),
     .ok (.array [.null, .null, .null])⟩,
   ⟨ascii "*3\r\n$3\r\nsEt\r\n" ++ keyArg ++ ascii "$4\r\n" ++ binary ++ ascii "\r\n", ofFoundation (.set key binary), .ok .ok⟩,
   ⟨ascii "APPEND \"\\x00\\xff\" !\r\n", ofFoundation (.append key (ascii "!")),
     .ok (.integer 5)⟩,
   ⟨ascii "STRLEN \"\\x00\\xff\"\r\n", ofFoundation (.strlen key), .ok (.integer 5)⟩,
   ⟨ascii "GETRANGE \"\\x00\\xff\" -2 -1\r\n", ofFoundation (.getrange key (-2) (-1)),
     .ok (.bulk [0x0a, 0x21])⟩,
   ⟨ascii "SETRANGE \"\\x00\\xff\" 6 Z\r\n",
     ofFoundation (.setrange key 6 (ascii "Z")), .ok (.integer 7)⟩,
   ⟨ascii "gEt \"\\x00\\xff\"\r\n", ofFoundation (.get key), .ok (.bulk padded)⟩,
   ⟨ascii "MSET b first b GET c x\r\n", ofFoundation (.mset b first [(b, keyword), (c, x)]),
     .ok .ok⟩,
   ⟨ascii "MGET b \"\\x00\\xff\" b missing\r\n", ofFoundation (.mget b [key, b, missing]),
     .ok (.array [.bulk keyword, .bulk padded, .bulk keyword, .null])⟩,
   ⟨ascii "SET \"\\x00\\xff\" done xX gEt\r\n",
     .inr (.set key finished (.get (some .xx))), .ok (.bulk padded)⟩,
   ⟨ascii "HSET h f x\r\n", .inl (ofHash (.inl (.hset h (f, x) []))), .ok (.integer 1)⟩,
   ⟨ascii "SADD s x\r\n", .inl (ofSet (.sadd s x [])), .ok (.integer 1)⟩,
   ⟨ascii "DEL c c missing\r\n", ofFoundation (.del c [c, missing]), .ok (.integer 1)⟩]

private def queueSlots : List Slot :=
  operations.mapIdx fun i _ => ⟨101 + 2 * i, 2 + 2 * i, 3 + 2 * i⟩

private def queuedBytes : Bytes := operations.flatMap FixtureCall.bytes
private def replies : List Response := operations.map FixtureCall.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨200, 34, 35⟩
private def readSlot : Slot := ⟨400, 36, 37⟩
private def readBytes := ascii "*2\r\n$3\r\nGET\r\n" ++ keyArg
private def multiBytes := ascii "mUlTi\r\n"
private def execBytes := ascii "*1\r\n$4\r\neXeC\r\n"

private def calls : History Request :=
  (queueSlots.zip operations).map fun (slot, item) => invoke 0 slot item.request

private def readCall : Invocation Action := invoke 0 readSlot (.command (ofFoundation (.get key)))
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def decoded : Decoded := ⟨[], some batch, [invoke 0 readSlot (ofFoundation (.get key))]⟩

private def transaction : ClientLog :=
  ⟨0, multiBytes ++ queuedBytes ++ execBytes ++ readBytes,
    .transaction [] multiSlot queueSlots execSlot [readSlot]⟩

private def responseAt (id : Nat) : Response :=
  ((queueSlots.zip replies).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def execReplyAt (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id == execSlot.id then .exec replies
  else .command (.ok (.bulk finished))

private def execHistory : Completed Action ActionReply :=
  ⟨[batch.call 0, readCall], FrameReply.actionReply ∘ execReplyAt⟩

private def unbatched : WireHistory.ClientLog := ⟨0, queuedBytes, queueSlots⟩
private def unbatchedHistory : Completed Request Response := ⟨calls, responseAt⟩

private def empty := Data.Store.empty
private def pushed := empty.write key (some (.list x []))
private def setPlain := pushed.setString key binary
private def grown := setPlain.setString key appended
private def ranged := grown.setString key padded
private def msetStore := ((ranged.setString b first).setString b keyword).setString c x
private def rewritten := msetStore.setString key finished
private def hashed := rewritten.write h (some (.hash ⟨[(f, x)], by decide, by decide⟩))
private def added := hashed.write s (some (.memberSet ⟨[x], by decide, by decide⟩))
private def ending := added.write c none

private theorem fifoLegal :
    State.Legal (WireHistory.Foundation.atomic Limits.default) empty
      (batchLog batch.fifo replies) ending := by
  exact ⟨pushed, rfl, pushed, rfl, pushed, rfl, pushed, rfl, setPlain, rfl, grown, rfl,
    grown, rfl, grown, rfl, ranged, rfl, ranged, rfl, msetStore, rfl, msetStore, rfl,
    rewritten, rfl, hashed, ⟨_, rfl, rfl, rfl⟩, added, ⟨[], rfl⟩, ending, rfl, rfl⟩

private theorem completed :
    complete [transaction] execReplyAt = some execHistory := by cbv

/-- All queued replies and the following singleton read refer to the same full store. -/
theorem execReplay :
    wireReplay Limits.default empty [transaction] execReplyAt [0, 0]
      (serialLog execHistory.reply execHistory.calls, ending) := by
  apply (wireReplay_iff _ _ _ _ _ _ completed).mpr
  exact ⟨_, rfl, rfl, .cons ⟨rfl, fifoLegal⟩ (.cons rfl (.nil _))⟩

/-- The same mixed bytes replay unbatched with the exact replies and full final store. -/
theorem unbatchedReplay :
    ∃ choices, WireHistory.Foundation.wireReplay Limits.default empty [unbatched] responseAt choices
      (serialLog responseAt calls, ending) := by
  apply (WireHistory.Foundation.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory, ?_, calls, ?_, ?_, ?_, ?_⟩
  · cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate operations.length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · rfl
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl
  · exact fifoLegal

/-- Expand the replayed batch at its original frame IDs and recover exact replies
and the connecting store for the following singleton read. -/
theorem fifoOccurrences :
    (batch.occurrences replies).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
      ∃ after, State.Legal (WireHistory.Foundation.atomic Limits.default) empty
        ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic Limits.default) after (serialLog execHistory.reply [readCall]) ending := by
  have source := (decodeClient_iff transaction decoded).mp (by cbv)
  obtain ⟨_, _, _, before, after, initial, ids, requests, observed, fifo, tail⟩ :=
    WireExec.replay_execWith WireHistory.Foundation.decodeLog_iff
      (WireHistory.Foundation.observedStep_eq Limits.default)
      (log := transaction) (batch := batch) (front := [])
      (back := serialLog execHistory.reply [readCall]) (replies := replies)
      (List.mem_cons_self ..) rfl source execReplay
  change empty = before at initial
  exact ⟨ids, requests, observed, after, initial.symm ▸ fifo, tail⟩

private def badSet := ascii "SET b v NX XX\r\n"
private def shortSet := ascii "SET b\r\n"
private def badComparison := ascii "SET b v GET IFEQ\r\n"
private def repeatedGet := ascii "SET b v GET GET\r\n"
private def keepTTL := ascii "SET b v KEEPTTL\r\n"
private def oddPairs := ascii "MSET b v c\r\n"
private def noncanonical := ascii "GETRANGE b 01 -1\r\n"
private def nextFrame := ascii "GET b\r\n"

private def rejectionCases : List (Bytes × WireHistory.Foundation.Error) :=
  [(badSet, .inl (.string .setOptions)), (shortSet, .inl (.string (.wrongArity .set))),
   (badComparison, .inl (.string .setOptions)), (repeatedGet, .inl (.string .setOptions)),
   (keepTTL, .inl (.string .setOptions)), (oddPairs, .inr (.wrongArity .mset)),
   (noncanonical, .inr (.invalidInteger .getrange))]

theorem rejectionBoundaries :
    ∀ item ∈ rejectionCases,
      WireHistory.Foundation.decodeFrame (item.1 ++ nextFrame) = .ok (.error item.2, nextFrame) := by
  simp only [rejectionCases, List.mem_cons, List.not_mem_nil, or_false]
  rintro item (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> cbv

example : WireHistory.Foundation.decodeFrame (ascii "*2\r\n$3\r\nGET\r\n") = .error .incomplete := by cbv

example : decodeClient ⟨0, multiBytes ++ badSet ++ execBytes,
    .transaction [] multiSlot [⟨101, 2, 3⟩] execSlot []⟩ = none := by cbv

example : WireExec.Strings.decodeClient transaction = none := by cbv

/-- Exact checked byte streams and reply vectors for the pinned differential. -/
public def probeFrames : List (Bytes × List FrameReply) :=
  [(queuedBytes, replies.map .command),
   (transaction.bytes, .multiOK :: queueSlots.map (fun _ => .queued) ++ [.exec replies, .command (.ok (.bulk finished))])]

public def probeStore : List (Key × Option Data.Value) :=
  [key, b, c, h, s, missing].map fun k => (k, ending k)

/-- Redis-only expectations for byte shapes excluded by the clean grammar. Each
pipeline starts with b = seed and follows the rejected model frame with GET b. -/
public def probeBoundaries : List (Bytes × Except String Data.Reply × Bytes) :=
  [(badSet ++ nextFrame, .error "ERR syntax error", ascii "seed"),
   (shortSet ++ nextFrame, .error "ERR wrong number of arguments for 'set' command", ascii "seed"),
   (badComparison ++ nextFrame, .error "ERR syntax error", ascii "seed"),
   (repeatedGet ++ nextFrame, .ok (.bulk (ascii "seed")), ascii "v"),
   (keepTTL ++ nextFrame, .ok .ok, ascii "v"),
   (oddPairs ++ nextFrame, .error "ERR wrong number of arguments for 'mset' command", ascii "seed"),
   (noncanonical ++ nextFrame, .error "ERR value is not an integer or out of range", ascii "seed")]

end Silmaril.Servers.Redis.WireExec.Foundation
