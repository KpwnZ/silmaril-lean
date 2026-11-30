module

public import Silmaril.Servers.Redis.WireExec.Keyspace.Defs
import Silmaril.Servers.Redis.WireExec.Keyspace.Thms
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Keyspace.Thms
import Silmaril.Servers.Redis.Trace.Thms
import all Silmaril.Servers.Redis.Data.Keyspace.Defs

namespace Silmaril.Servers.Redis.WireExec.Keyspace

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot)
open ListArgv (ascii)

private def source : Bytes := [0, 0xff]
private def destination := ascii "dst"
private def missing := ascii "missing"
private def replica := ascii "replica"
private def payload : Bytes := [0, 0xff, 0x0d, 0x0a]
private def old := ascii "old"
private def srcArg := ascii "$2\r\n" ++ source ++ ascii "\r\n"

private abbrev foundation (request : Data.Command) : Request :=
  .inl (WireHistory.Foundation.ofFoundation request)

private structure FixtureCall where
  bytes : Bytes
  request : Request
  reply : Response

private def operations : List FixtureCall :=
  [⟨ascii "*3\r\n$3\r\nsEt\r\n" ++ srcArg ++ ascii "$4\r\n" ++ payload ++ ascii "\r\n",
    foundation (.set source payload), .ok .ok⟩,
   ⟨ascii "LPUSH dst old\r\n", foundation (.lpush destination old []), .ok (.integer 1)⟩,
   ⟨ascii "GET dst\r\n", foundation (.get destination), .error .wrongType⟩,
   ⟨ascii "eXiStS \"\\x00\\xff\" dst \"\\x00\\xff\" missing\r\n",
    .inr (.exists source [destination, source, missing]), .ok (.integer 3)⟩,
   ⟨ascii "TYPE dst\r\n", .inr (.type destination), .ok (.status "list")⟩,
   ⟨ascii "COPY \"\\x00\\xff\" dst\r\n", .inr (.copy source destination false), .ok (.integer 0)⟩,
   ⟨ascii "*4\r\n$4\r\nCoPy\r\n" ++ srcArg ++ ascii "$3\r\ndst\r\n$7\r\nrEpLaCe\r\n",
    .inr (.copy source destination true), .ok (.integer 1)⟩,
   ⟨ascii "TYPE dst\r\n", .inr (.type destination), .ok (.status "string")⟩,
   ⟨ascii "RENAME missing missing\r\n", .inr (.rename missing missing), .error .noSuchKey⟩,
   ⟨ascii "RENAMENX missing missing\r\n", .inr (.renamenx missing missing), .error .noSuchKey⟩,
   ⟨ascii "COPY missing missing\r\n", .inr (.copy missing missing false), .error .sameObject⟩,
   ⟨ascii "COPY \"\\x00\\xff\" \"\\x00\\xff\" REPLACE\r\n",
    .inr (.copy source source true), .error .sameObject⟩,
   ⟨ascii "RENAME \"\\x00\\xff\" \"\\x00\\xff\"\r\n", .inr (.rename source source), .ok .ok⟩,
   ⟨ascii "RENAMENX \"\\x00\\xff\" \"\\x00\\xff\"\r\n",
    .inr (.renamenx source source), .ok (.integer 0)⟩,
   ⟨ascii "RENAMENX \"\\x00\\xff\" dst\r\n", .inr (.renamenx source destination), .ok (.integer 0)⟩,
   ⟨ascii "COPY missing dst REPLACE\r\n", .inr (.copy missing destination true), .ok (.integer 0)⟩,
   ⟨ascii "SET \"\" old\r\n", foundation (.set [] old), .ok .ok⟩,
   ⟨ascii "RENAME dst \"\"\r\n", .inr (.rename destination []), .ok .ok⟩,
   ⟨ascii "RENAMENX \"\\x00\\xff\" dst\r\n", .inr (.renamenx source destination), .ok (.integer 1)⟩,
   ⟨ascii "TOUCH dst dst \"\" missing\r\n",
    .inr (.touch destination [destination, [], missing]), .ok (.integer 3)⟩,
   ⟨ascii "UNLINK dst dst missing \"\\x00\\xff\"\r\n",
    .inr (.unlink destination [destination, missing, source]), .ok (.integer 1)⟩,
   ⟨ascii "TYPE dst\r\n", .inr (.type destination), .ok (.status "none")⟩,
   ⟨ascii "COPY \"\" replica\r\n", .inr (.copy [] replica false), .ok (.integer 1)⟩,
   ⟨ascii "GET \"\"\r\n", foundation (.get []), .ok (.bulk payload)⟩]

private def queueSlots : List Slot :=
  operations.mapIdx fun i _ => ⟨101 + 2 * i, 2 + 2 * i, 3 + 2 * i⟩

private def queuedBytes : Bytes := operations.flatMap FixtureCall.bytes
private def replies : List Response := operations.map FixtureCall.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨200, 2 + 2 * operations.length, 3 + 2 * operations.length⟩
private def readSlot : Slot := ⟨400, execSlot.returned + 1, execSlot.returned + 2⟩
private def readBytes := ascii "*2\r\n$3\r\nGET\r\n$0\r\n\r\n"
private def multiBytes := ascii "mUlTi\r\n"
private def execBytes := ascii "*1\r\n$4\r\neXeC\r\n"

private def calls : History Request :=
  (queueSlots.zip operations).map fun (slot, item) => invoke 0 slot item.request

private def readCall : Invocation Action := invoke 0 readSlot (.command (foundation (.get [])))
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def decoded : Decoded := ⟨[], some batch, [invoke 0 readSlot (foundation (.get []))]⟩

private def transaction : ClientLog :=
  ⟨0, multiBytes ++ queuedBytes ++ execBytes ++ readBytes,
    .transaction [] multiSlot queueSlots execSlot [readSlot]⟩

private def responseAt (id : Nat) : Response :=
  ((queueSlots.zip replies).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def execReplyAt (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id == execSlot.id then .exec replies
  else .command (.ok (.bulk payload))

private def execHistory : Completed Action ActionReply :=
  ⟨[batch.call 0, readCall], FrameReply.actionReply ∘ execReplyAt⟩

private def unbatched : WireHistory.ClientLog := ⟨0, queuedBytes, queueSlots⟩
private def unbatchedHistory : Completed Request Response := ⟨calls, responseAt⟩

private def empty := Data.Store.empty
private def written := empty.setString source payload
private def pushed := written.write destination (some (.list old []))
private def copied := pushed.setString destination payload
private def ready := copied.setString [] old
private def renamed := (ready.write destination none).setString [] payload
private def moved := (renamed.write source none).setString destination payload
private def removed := moved.write destination none
private def ending := removed.setString replica payload

private theorem fifoLegal :
    State.Legal (WireHistory.Keyspace.atomic Limits.default) empty
      (batchLog batch.fifo replies) ending := by
  exact ⟨written, rfl, pushed, rfl, pushed, rfl, pushed, rfl, pushed, rfl, pushed, rfl,
    copied, rfl, copied, rfl, copied, rfl, copied, rfl, copied, rfl, copied, rfl, copied, rfl,
    copied, rfl, copied, rfl, copied, rfl, ready, rfl, renamed, rfl, moved, rfl, moved, rfl,
    removed, rfl, removed, rfl, ending, rfl, ending, rfl, rfl⟩

private theorem completed :
    complete [transaction] execReplyAt = some execHistory := by cbv

/-- The outer history includes the entire EXEC reply and the read of its ending store. -/
theorem execReplay :
    wireReplay Limits.default empty [transaction] execReplyAt [0, 0]
      (serialLog execHistory.reply execHistory.calls, ending) := by
  apply (wireReplay_iff _ _ _ _ _ _ completed).mpr
  exact ⟨_, rfl, rfl, .cons ⟨rfl, fifoLegal⟩ (.cons rfl (.nil _))⟩

/-- Replay the same frames without EXEC at their original occurrence IDs. -/
theorem unbatchedReplay :
    ∃ choices, WireHistory.Keyspace.wireReplay Limits.default empty [unbatched] responseAt choices
      (serialLog responseAt calls, ending) := by
  apply (WireHistory.Keyspace.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory, ?_, calls, ?_, rfl, ?_, ?_⟩
  · cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate operations.length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl
  · exact fifoLegal

/-- Expand EXEC into its queued IDs, typed requests, concrete replies and connecting store. -/
theorem fifoOccurrences :
    (batch.occurrences replies).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
      ∃ after, State.Legal (WireHistory.Keyspace.atomic Limits.default) empty
        ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic Limits.default) after (serialLog execHistory.reply [readCall]) ending := by
  have decodedSource := (decodeClient_iff transaction decoded).mp (by cbv)
  obtain ⟨_, _, _, before, after, initial, ids, requests, observed, fifo, tail⟩ :=
    replay_exec
      (log := transaction) (batch := batch) (front := [])
      (back := serialLog execHistory.reply [readCall]) (replies := replies)
      (List.mem_cons_self ..) rfl decodedSource execReplay
  change empty = before at initial
  exact ⟨ids, requests, observed, after, initial.symm ▸ fifo, tail⟩

private abbrev Boundary := Bytes × KeyspaceArgv.Error × Except String Data.Reply × Data.Reply

private def wrongArity (name : String) : Except String Data.Reply :=
  .error s!"ERR wrong number of arguments for '{name}' command"

private def syntaxError : Except String Data.Reply := .error "ERR syntax error"
private def seed : Data.Reply := .bulk (ascii "seed")
private def nextFrame := ascii "GET dst\r\n"

private def boundaries : List Boundary :=
  [(ascii "EXISTS\r\n", .wrongArity .exists, wrongArity "exists", .null),
   (ascii "TYPE\r\n", .wrongArity .type, wrongArity "type", .null),
   (ascii "TYPE src dst\r\n", .wrongArity .type, wrongArity "type", .null),
   (ascii "RENAME src\r\n", .wrongArity .rename, wrongArity "rename", .null),
   (ascii "RENAMENX src dst extra\r\n", .wrongArity .renamenx, wrongArity "renamenx", .null),
   (ascii "COPY src\r\n", .wrongArity .copy, wrongArity "copy", .null),
   (ascii "UNLINK\r\n", .wrongArity .unlink, wrongArity "unlink", .null),
   (ascii "TOUCH\r\n", .wrongArity .touch, wrongArity "touch", .null),
   (ascii "COPY src dst UNKNOWN\r\n", .copyOptions, syntaxError, .null),
   (ascii "COPY src dst DB\r\n", .copyOptions, syntaxError, .null),
   (ascii "COPY src dst DB 0\r\n", .copyOptions, .ok (.integer 1), seed),
   (ascii "COPY src dst REPLACE REPLACE\r\n", .copyOptions, .ok (.integer 1), seed),
   (ascii "*4\r\n$4\r\nCOPY\r\n$3\r\nsrc\r\n$3\r\ndst\r\n$9\r\nREPLACE" ++ [0, 0xff] ++ ascii "\r\n",
     .copyOptions, .ok (.integer 1), seed)]

set_option maxHeartbeats 2000000 in
theorem rejectionBoundaries :
    ∀ item ∈ boundaries,
      WireHistory.Keyspace.decodeFrame (item.1 ++ nextFrame) =
        .ok (.error (.inr item.2.1), nextFrame) := by
  simp only [boundaries, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | exact List.forall_mem_nil _ | cbv

example : WireHistory.Keyspace.decodeFrame (ascii "*3\r\n$4\r\nCOPY\r\n") = .error .incomplete := by cbv

example : decodeClient ⟨0, multiBytes ++ ascii "COPY src dst DB 0\r\n" ++ execBytes,
    .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨200, 4, 5⟩ []⟩ = none := by cbv

/-- The same checked requests and replies feed the differential runner. -/
public def probeFrames : List (Bytes × List FrameReply) :=
  [(queuedBytes, replies.map .command),
   (transaction.bytes, .multiOK :: queueSlots.map (fun _ => .queued) ++ [.exec replies, .command (.ok (.bulk payload))])]

public def probeStore : List (Key × Option Data.Value) :=
  [source, destination, [], replica, missing].map fun key => (key, ending key)

/-- Each upstream boundary pipeline starts with src = seed and dst missing. -/
public def probeBoundaries : List (Bytes × Except String Data.Reply × Data.Reply) :=
  boundaries.map fun (bytes, _, first, followup) => (bytes ++ nextFrame, first, followup)

end Silmaril.Servers.Redis.WireExec.Keyspace
