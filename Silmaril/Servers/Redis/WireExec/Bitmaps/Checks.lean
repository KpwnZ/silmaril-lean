module

public import Silmaril.Servers.Redis.WireExec.Bitmaps.Defs
import Silmaril.Servers.Redis.WireExec.Bitmaps.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Thms
import Silmaril.Servers.Redis.Trace.Thms
import all Silmaril.Servers.Redis.Data.Bitmaps.Defs
import all Silmaril.Servers.Redis.Data.Keyspace.Defs

namespace Silmaril.Servers.Redis.WireExec.Bitmaps

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot)
open ListArgv (ascii)

private def binary : Key := [0, 0xff]
private def copyKey := ascii "copy"
private def listKey := ascii "list"
private def absent := ascii "absent"
private def item : Bytes := [0x0d, 0x0a]
private def payload : Bytes := [0x80, 1]

private def binaryArg := ascii "$2\r\n" ++ binary ++ ascii "\r\n"

private abbrev foundation (request : Data.Command) : Request :=
  .inl (.inl (WireHistory.Foundation.ofFoundation request))

private abbrev bitmap (request : Data.Bitmaps.Command) : Request := .inr request

private structure FixtureCall where
  bytes : Bytes
  request : Request
  reply : Response

private def operations : List FixtureCall :=
  [⟨ascii "*3\r\n$6\r\naPpEnD\r\n" ++ binaryArg ++ ascii "$1\r\n" ++ [0x80] ++ ascii "\r\n",
     foundation (.append binary [0x80]), .ok (.integer 1)⟩,
   ⟨ascii "sEtBiT \"\\x00\\xff\" 15 1\r\n", bitmap (.setbit binary 15 1), .ok (.integer 0)⟩,
   ⟨ascii "SETBIT \"\\x00\\xff\" 15 1\r\n", bitmap (.setbit binary 15 1), .ok (.integer 1)⟩,
   ⟨ascii "*3\r\n$6\r\ngEtBiT\r\n" ++ binaryArg ++ ascii "$2\r\n15\r\n", bitmap (.getbit binary 15), .ok (.integer 1)⟩,
   ⟨ascii "BITCOUNT \"\\x00\\xff\"\r\n", bitmap (.bitcount binary none), .ok (.integer 2)⟩,
   ⟨ascii "BITCOUNT \"\\x00\\xff\" 0 0\r\n", bitmap (.bitcount binary (some ⟨0, 0, .byte⟩)),
     .ok (.integer 1)⟩,
   ⟨ascii "BITCOUNT \"\\x00\\xff\" -1 -1 bYtE\r\n", bitmap (.bitcount binary (some ⟨-1, -1, .byte⟩)),
     .ok (.integer 1)⟩,
   ⟨ascii "BITCOUNT \"\\x00\\xff\" 1 -2 bIt\r\n", bitmap (.bitcount binary (some ⟨1, -2, .bit⟩)),
     .ok (.integer 0)⟩,
   ⟨ascii "BITCOUNT \"\\x00\\xff\" -9223372036854775808 9223372036854775807 BIT\r\n",
     bitmap (.bitcount binary (some ⟨-9223372036854775808, 9223372036854775807, .bit⟩)),
     .ok (.integer 2)⟩,
   ⟨ascii "BITCOUNT \"\\x00\\xff\" -1 -2 BIT\r\n", bitmap (.bitcount binary (some ⟨-1, -2, .bit⟩)),
     .ok (.integer 0)⟩,
   ⟨ascii "COPY \"\\x00\\xff\" copy\r\n", .inl (.inr (.copy binary copyKey false)), .ok (.integer 1)⟩,
   ⟨ascii "*3\r\n$5\r\nLPUSH\r\n$4\r\nlist\r\n$2\r\n" ++ item ++ ascii "\r\n",
     foundation (.lpush listKey item []), .ok (.integer 1)⟩,
   ⟨ascii "GETBIT list 0\r\n", bitmap (.getbit listKey 0), .error .wrongType⟩,
   ⟨ascii "SETBIT list -1 2\r\n", bitmap (.setbit listKey (-1) 2), .error .offsetOutOfRange⟩,
   ⟨ascii "SETBIT list 0 2\r\n", bitmap (.setbit listKey 0 2), .error .invalidBitValue⟩,
   ⟨ascii "GETBIT \"\\x00\\xff\" 8388608\r\n", bitmap (.getbit binary 8388608), .error .offsetOutOfRange⟩,
   ⟨ascii "GETBIT \"\\x00\\xff\" 8388607\r\n", bitmap (.getbit binary 8388607), .ok (.integer 0)⟩,
   ⟨ascii "SETBIT \"\" 7 0\r\n", bitmap (.setbit [] 7 0), .ok (.integer 0)⟩,
   ⟨ascii "BITCOUNT absent -1 1 BYTE\r\n", bitmap (.bitcount absent (some ⟨-1, 1, .byte⟩)),
     .ok (.integer 0)⟩,
   ⟨ascii "GETBIT absent 0\r\n", bitmap (.getbit absent 0), .ok (.integer 0)⟩]

private def limits : Limits := ⟨1048576⟩
private def queueSlots : List Slot :=
  operations.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def queuedBytes : Bytes := operations.flatMap FixtureCall.bytes
private def replies : List Response := operations.map FixtureCall.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨200, 42, 45⟩
private def readSlot : Slot := ⟨300, 43, 44⟩
private def readBytes := ascii "*2\r\n$3\r\nGET\r\n" ++ binaryArg
private def readRequest := foundation (.get binary)
private def multiBytes := ascii "mUlTi\r\n"
private def execBytes := ascii "*1\r\n$4\r\neXeC\r\n"

private def calls : History Request :=
  (queueSlots.zip operations).map fun (slot, command) => invoke 0 slot command.request

private def observer : ClientLog := ⟨1, readBytes, .commands [readSlot]⟩
private def readCall : Invocation Action := invoke observer.client readSlot (.command readRequest)
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def transaction : ClientLog :=
  ⟨0, multiBytes ++ queuedBytes ++ execBytes, .transaction [] multiSlot queueSlots execSlot []⟩

private def responseAt (id : Nat) : Response :=
  ((queueSlots.zip replies).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def execReplyAt (observation : Response) (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id == execSlot.id then .exec replies
  else .command observation

private def execHistory (observation : Response) : Completed Action ActionReply :=
  ⟨[batch.call 0, readCall], FrameReply.actionReply ∘ execReplyAt observation⟩

private def unbatched : WireHistory.ClientLog := ⟨0, queuedBytes, queueSlots⟩
private def unbatchedHistory : Completed Request Response := ⟨calls, responseAt⟩

private def empty := Data.Store.empty
private def appended := empty.setString binary [0x80]
private def written := appended.setString binary payload
private def rewritten := written.setString binary payload
private def copied := rewritten.setString copyKey payload
private def pushed := copied.write listKey (some (.list item []))
private def ending := pushed.setString [] [0]

private theorem fifoLegal :
    State.Legal (WireHistory.Bitmaps.atomic limits) empty (batchLog batch.fifo replies) ending := by
  exact ⟨appended, rfl, written, rfl, rewritten, rfl, rewritten, rfl, rewritten, rfl, rewritten, rfl,
    rewritten, rfl, rewritten, rfl, rewritten, rfl, rewritten, rfl, copied, rfl, pushed, rfl, pushed, rfl,
    pushed, rfl, pushed, rfl, pushed, rfl, pushed, rfl, ending, rfl, ending, rfl, ending, rfl, rfl⟩

private theorem completed (observation : Response) :
    complete [transaction, observer] (execReplyAt observation) = some (execHistory observation) := by cbv

/-- The two orders both replay, with the same mixed EXEC array and entire final store. -/
theorem execBothOrders :
    wireReplay limits empty [transaction, observer] (execReplyAt (.ok .null)) [1, 0]
      (serialLog (execHistory (.ok .null)).reply [readCall, batch.call 0], ending) ∧
    wireReplay limits empty [transaction, observer] (execReplyAt (.ok (.bulk payload))) [0, 0]
      (serialLog (execHistory (.ok (.bulk payload))).reply [batch.call 0, readCall], ending) := by
  constructor
  · apply (wireReplay_iff _ _ _ _ _ _ (completed _)).mpr
    exact ⟨_, rfl, rfl, .cons rfl (.cons ⟨rfl, fifoLegal⟩ (.nil _))⟩
  · apply (wireReplay_iff _ _ _ _ _ _ (completed _)).mpr
    exact ⟨_, rfl, rfl, .cons ⟨rfl, fifoLegal⟩ (.cons rfl (.nil _))⟩

/-- In every replay to this full ending store, the observer sees the absent or complete
bitmap according to its outer position. In particular it cannot see the appended prefix. -/
theorem fixtureObserver {observation : Response} {choices : List Nat} {outer}
    (h : wireReplay limits empty [transaction, observer] (execReplyAt observation) choices
      (outer, ending)) :
    (outer = serialLog (execHistory observation).reply [readCall, batch.call 0] ∧
      observation = .ok .null) ∨
    (outer = serialLog (execHistory observation).reply [batch.call 0, readCall] ∧
      observation = .ok (.bulk payload)) := by
  have readOnly (store next : Data.Store)
      (seen : WireHistory.Bitmaps.atomic limits store readRequest observation next) : next = store := by
    change Data.step limits store (.get binary) = (observation, next) at seen
    cases h : store.getString binary <;> simpa [Data.step, Data.execute, h] using (congrArg Prod.snd seen).symm
  obtain ⟨_, before | after⟩ := observer_before_or_after (batch := batch) (observer := readCall)
    rfl rfl rfl rfl readOnly (completed observation) h
  · exact .inl ⟨before.1, (congrArg Prod.fst before.2).symm⟩
  · exact .inr ⟨after.1, (congrArg Prod.fst after.2).symm⟩

/-- The same mixed frames also replay unbatched at their original IDs. -/
theorem unbatchedReplay :
    ∃ choices, WireHistory.Bitmaps.wireReplay limits empty [unbatched] responseAt choices
      (serialLog responseAt calls, ending) := by
  apply (WireHistory.Bitmaps.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory, ?_, calls, ?_, rfl, ?_, fifoLegal⟩
  · cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate operations.length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

/-- Expand the replayed EXEC with the original queued IDs, exact reply order and the
entire resulting store. The repeated SETBIT has a distinct occurrence and reply. -/
theorem fifoOccurrences :
    (batch.occurrences replies).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
      ∃ after, State.Legal (WireHistory.Bitmaps.atomic limits) empty
        ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic limits) after
          (serialLog (execHistory (.ok (.bulk payload))).reply [readCall]) ending := by
  have source := (decodeClient_iff transaction ⟨[], some batch, []⟩).mp (by cbv)
  obtain ⟨_, _, _, before, after, first, ids, requests, observed, fifo, tail⟩ :=
    replay_exec (log := transaction) (batch := batch) (front := [])
      (back := serialLog (execHistory (.ok (.bulk payload))).reply [readCall]) (replies := replies)
      (List.mem_cons_self ..) rfl source execBothOrders.2
  change empty = before at first
  exact ⟨ids, requests, observed, after, first.symm ▸ fifo, tail⟩

private abbrev Boundary := Bytes × BitmapArgv.Error × Except String Data.Reply

private def wrongArity (name : String) : Except String Data.Reply :=
  .error s!"ERR wrong number of arguments for '{name}' command"

private def syntaxError : Except String Data.Reply := .error "ERR syntax error"
private def offsetError : Except String Data.Reply := .error "ERR bit offset is not an integer or out of range"
private def rangeError : Except String Data.Reply := .error "ERR value is not an integer or out of range"
private def bitError : Except String Data.Reply := .error "ERR bit is not an integer or out of range"

private def loneEndpoint := ascii "BITCOUNT k 0\r\n"
private def boundaries : List Boundary :=
  [(ascii "GETBIT k\r\n", .wrongArity .getbit, wrongArity "getbit"),
   (ascii "SETBIT k 1 1 extra\r\n", .wrongArity .setbit, wrongArity "setbit"),
   (ascii "BITCOUNT\r\n", .wrongArity .bitcount, wrongArity "bitcount"),
   (loneEndpoint, .countSyntax, syntaxError),
   (ascii "BITCOUNT k 0 0 BYTE extra\r\n", .countSyntax, syntaxError),
   (ascii "BITCOUNT k 0 0 other\r\n", .countSyntax, syntaxError),
   (ascii "GETBIT k +1\r\n", .offsetInteger, offsetError),
   (ascii "GETBIT k -0\r\n", .offsetInteger, offsetError),
   (ascii "GETBIT k 9223372036854775808\r\n", .offsetInteger, offsetError),
   (ascii "*3\r\n$6\r\nGETBIT\r\n$1\r\nk\r\n$2\r\n" ++ [0x31, 0] ++ ascii "\r\n", .offsetInteger, offsetError),
   (ascii "SETBIT k 1 01\r\n", .bitInteger, bitError),
   (ascii "SETBIT k 1 -9223372036854775809\r\n", .bitInteger, bitError),
   (ascii "BITCOUNT k 0 -9223372036854775809 OTHER\r\n", .rangeInteger, rangeError),
   (ascii "BITCOUNT k \"\" 0\r\n", .rangeInteger, rangeError),
   (ascii "*5\r\n$8\r\nBITCOUNT\r\n$1\r\nk\r\n$1\r\n0\r\n$1\r\n0\r\n$5\r\nbIt" ++
      [0, 0xff] ++ ascii "\r\n",
    .countSyntax, .ok (.integer 1))]

private def followup := ascii "GET k\r\n"

set_option maxHeartbeats 2000000 in
theorem rejectionBoundaries :
    ∀ item ∈ boundaries,
      WireHistory.Bitmaps.decodeFrame (item.1 ++ followup) =
        .ok (.error (.inr item.2.1), followup) := by
  simp only [boundaries, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | exact List.forall_mem_nil _ | cbv

theorem framingAndExecRejection :
    WireHistory.Bitmaps.decodeFrame (ascii "*3\r\n$6\r\nGETBIT\r\n") = .error .incomplete ∧
    decodeClient ⟨0, multiBytes ++ loneEndpoint ++ execBytes,
      .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨200, 4, 5⟩ []⟩ = none := by
  constructor <;> cbv

theorem excludedRoutes :
    ["BITOP", "BITPOS", "BITFIELD", "BITFIELD_RO", "BITRANGEINTARRAY", "BITCONVERT", "BITROAROP"].all
      (fun name => (BitmapArgv.decode [ascii name]).isNone &&
        (WireHistory.Bitmaps.decode [ascii name]).toOption.isNone) = true := by cbv

/-- The pinned differential queues the frames, observes from another connection, runs
EXEC, then observes again from that connection. It also checks the unbatched sequence. -/
public def probeFrames : (Bytes × List FrameReply) × (Bytes × List FrameReply) ×
    (Bytes × List FrameReply) × (Bytes × List FrameReply) × (Bytes × List FrameReply) :=
  ((queuedBytes, replies.map .command),
   (multiBytes ++ queuedBytes, .multiOK :: queueSlots.map (fun _ => .queued)),
   (execBytes, [.exec replies]),
   (readBytes, [.command (.ok .null)]),
   (readBytes, [.command (.ok (.bulk payload))]))

public def probeStore : List (Key × Option Data.Value) :=
  [binary, copyKey, listKey, [], absent].map fun key => (key, ending key)

public def probeBoundaries : List (Bytes × Except String Data.Reply) :=
  boundaries.map fun (bytes, _, reply) => (bytes ++ followup, reply)

public def probeRejectedExec : Bytes := multiBytes ++ loneEndpoint ++ execBytes ++ followup

end Silmaril.Servers.Redis.WireExec.Bitmaps
