module

public import Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Defs
import Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.Trace.Thms
import all Silmaril.Servers.Redis.Data.Bitmaps.Defs
import all Silmaril.Servers.Redis.Data.Keyspace.Defs

namespace Silmaril.Servers.Redis.WireExec.Bitmaps.Extended

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot)
open ListArgv (ascii)

private def binary : Key := [0, 0xff]
private def item : Bytes := [0x0d, 0x0a]
private def payload : Bytes := [0xff, 0x80]
private def out := ascii "out"
private def listKey := ascii "list"
private def clip := ascii "clip"
private def combined := ascii "d"
private def single := ascii "single"
private def copyKey := ascii "copy"
private def absent := ascii "missing"

private def binaryArg := ascii "$2\r\n" ++ binary ++ ascii "\r\n"

private abbrev foundation (request : Data.Command) : Request :=
  .inl (.inl (WireHistory.Foundation.ofFoundation request))

private abbrev bitmap (request : Data.Bitmaps.Command) : Request := .inr request

private structure Call where
  bytes : Bytes
  request : Request
  reply : Response

private def integer (line : String) (request : Data.Bitmaps.Command) (value : Int) : Call :=
  ⟨ascii (line ++ "\r\n"), bitmap request, .ok (.integer value)⟩

private def repeated := ascii "SETBIT \"\\x00\\xff\" 8 1\r\n"

private def operations : List Call :=
  [⟨ascii "*3\r\n$6\r\naPpEnD\r\n" ++ binaryArg ++ ascii "$1\r\n" ++ [0xff] ++ ascii "\r\n",
     foundation (.append binary [0xff]), .ok (.integer 1)⟩,
   integer "bItPoS \"\\x00\\xff\" 0" (.bitpos binary 0 .whole) 8,
   integer "BITOP nOt out \"\\x00\\xff\"" (.bitop .not out binary []) 1,
   ⟨ascii "*3\r\n$5\r\nLPUSH\r\n$4\r\nlist\r\n$2\r\n" ++ item ++ ascii "\r\n",
     foundation (.lpush listKey item []), .ok (.integer 1)⟩,
   ⟨ascii "BITPOS list 1\r\n", bitmap (.bitpos listKey 1 .whole), .error .wrongType⟩,
   ⟨ascii "BITPOS list 2 -1\r\n", bitmap (.bitpos listKey 2 (.from (-1))), .error .invalidBitValue⟩,
   ⟨repeated, bitmap (.setbit binary 8 1), .ok (.integer 0)⟩,
   ⟨repeated, bitmap (.setbit binary 8 1), .ok (.integer 1)⟩,
   integer "BITPOS \"\\x00\\xff\" 0 -1" (.bitpos binary 0 (.from (-1))) 9,
   integer "BITPOS \"\\x00\\xff\" 0 0 0" (.bitpos binary 0 (.bounded ⟨0, 0, .byte⟩)) (-1),
   integer "BITPOS \"\\x00\\xff\" 1 -1 -1 bYtE" (.bitpos binary 1 (.bounded ⟨-1, -1, .byte⟩)) 8,
   integer "BITPOS \"\\x00\\xff\" 1 8 8 bIt" (.bitpos binary 1 (.bounded ⟨8, 8, .bit⟩)) 8,
   integer "BITPOS \"\\x00\\xff\" 1 -9223372036854775808 9223372036854775807 BIT"
     (.bitpos binary 1 (.bounded ⟨-9223372036854775808, 9223372036854775807, .bit⟩)) 0,
   integer "BITPOS missing 0 8 7 BIT" (.bitpos absent 0 (.bounded ⟨8, 7, .bit⟩)) 0,
   integer "BITPOS missing 1" (.bitpos absent 1 .whole) (-1),
   ⟨ascii "SET \"\" \"\"\r\n", foundation (.set [] []), .ok .ok⟩,
   integer "BITPOS \"\" 0" (.bitpos [] 0 .whole) (-1),
   integer "BITOP OR out \"\\x00\\xff\" missing" (.bitop .or out binary [absent]) 2,
   integer "BITOP AND clip \"\\x00\\xff\" missing" (.bitop .and clip binary [absent]) 2,
   integer "BITOP XOR out out \"\\x00\\xff\"" (.bitop .xor out out [binary]) 2,
   integer "BITOP DIFF d \"\\x00\\xff\" out" (.bitop .diff combined binary [out]) 2,
   integer "BITOP DIFF1 d out \"\\x00\\xff\"" (.bitop .diff1 combined out [binary]) 2,
   integer "BITOP ANDOR d \"\\x00\\xff\" out \"\\x00\\xff\""
     (.bitop .andor combined binary [out, binary]) 2,
   ⟨ascii "*6\r\n$5\r\nBITOP\r\n$3\r\nONE\r\n$6\r\nsingle\r\n" ++ binaryArg ++ binaryArg ++
      ascii "$3\r\nout\r\n",
     bitmap (.bitop .one single binary [binary, out]), .ok (.integer 2)⟩,
   ⟨ascii "BITOP OR out \"\\x00\\xff\" list\r\n",
     bitmap (.bitop .or out binary [listKey]), .error .wrongType⟩,
   integer "BITOP ONE list \"\\x00\\xff\"" (.bitop .one listKey binary []) 2,
   integer "BITOP OR out missing \"\"" (.bitop .or out absent [[]]) 0,
   ⟨ascii "COPY single copy\r\n", .inl (.inr (.copy single copyKey false)), .ok (.integer 1)⟩,
   integer "BITCOUNT \"\\x00\\xff\" 0 1" (.bitcount binary (some ⟨0, 1, .byte⟩)) 9]

private def limits : Limits := ⟨1048576⟩
private def queueSlots : List Slot :=
  operations.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def queuedBytes : Bytes := operations.flatMap Call.bytes
private def replies : List Response := operations.map Call.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨200, 2 + 2 * operations.length, 5 + 2 * operations.length⟩
private def readSlot : Slot := ⟨300, execSlot.invoked + 1, execSlot.invoked + 2⟩
private def readBytes := ascii "GET d\r\n"
private def readRequest := foundation (.get combined)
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
private def appended := empty.setString binary [0xff]
private def inverted := appended.setString out [0]
private def pushed := inverted.write listKey (some (.list item []))
private def written := pushed.setString binary payload
private def rewritten := written.setString binary payload
private def withEmptyKey := rewritten.setString [] []
private def disjoined := withEmptyKey.setString out payload
private def clipped := disjoined.setString clip [0, 0]
private def aliased := clipped.setString out [0, 0]
private def diffed := aliased.setString combined payload
private def reverseDiffed := diffed.setString combined payload
private def combinedAgain := reverseDiffed.setString combined payload
private def singled := combinedAgain.setString single [0, 0]
private def replaced := singled.setString listKey payload
private def deleted := replaced.write out none
private def ending := deleted.setString copyKey [0, 0]

private theorem fifoLegal :
    State.Legal (WireHistory.Bitmaps.Extended.atomic limits) empty (batchLog batch.fifo replies) ending := by
  exact ⟨appended, rfl, appended, rfl, inverted, rfl, pushed, rfl, pushed, rfl, pushed, rfl, written, rfl,
    rewritten, rfl, rewritten, rfl, rewritten, rfl, rewritten, rfl, rewritten, rfl, rewritten, rfl,
    rewritten, rfl, rewritten, rfl, withEmptyKey, rfl, withEmptyKey, rfl, disjoined, rfl, clipped, rfl,
    aliased, rfl, diffed, rfl, reverseDiffed, rfl, combinedAgain, rfl, singled, rfl, singled, rfl,
    replaced, rfl, deleted, rfl, ending, rfl, ending, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem completed (observation : Response) :
    complete [transaction, observer] (execReplyAt observation) = some (execHistory observation) := by cbv

/-- The mixed EXEC has the same entire final store in the two observer orders. -/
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

theorem fixtureObserver {observation : Response} {choices : List Nat} {outer}
    (h : wireReplay limits empty [transaction, observer] (execReplyAt observation) choices
      (outer, ending)) :
    (outer = serialLog (execHistory observation).reply [readCall, batch.call 0] ∧
      observation = .ok .null) ∨
    (outer = serialLog (execHistory observation).reply [batch.call 0, readCall] ∧
      observation = .ok (.bulk payload)) := by
  have readOnly (store next : Data.Store)
      (seen : WireHistory.Bitmaps.Extended.atomic limits store readRequest observation next) : next = store := by
    change Data.step limits store (.get combined) = (observation, next) at seen
    cases h : store.getString combined <;>
      simpa [Data.step, Data.execute, h] using (congrArg Prod.snd seen).symm
  obtain ⟨_, before | after⟩ := observer_before_or_after (batch := batch) (observer := readCall)
    rfl rfl rfl rfl readOnly (completed observation) h
  · exact .inl ⟨before.1, (congrArg Prod.fst before.2).symm⟩
  · exact .inr ⟨after.1, (congrArg Prod.fst after.2).symm⟩

set_option maxHeartbeats 2000000 in
theorem unbatchedReplay :
    ∃ choices, WireHistory.Bitmaps.Extended.wireReplay limits empty [unbatched] responseAt choices
      (serialLog responseAt calls, ending) := by
  apply (WireHistory.Bitmaps.Extended.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory, ?_, calls, ?_, rfl, ?_, fifoLegal⟩
  · cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate operations.length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

set_option maxHeartbeats 2000000 in
theorem queuedSlots :
    decodeClient transaction = some ⟨[], some batch, []⟩ ∧
      batch.queued.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = queueSlots ∧
      (batch.call 0).id = execSlot.id := by
  constructor <;> cbv

/-- The same request bytes occupy two distinct IDs and return distinct replies.
The wrong-type failures precede the later successful writes at their exact indices. -/
theorem repeatedOccurrences :
    (batch.occurrences replies)[4]? = some (113, ⟨4, bitmap (.bitpos listKey 1 .whole), .error .wrongType⟩) ∧
    (batch.occurrences replies)[6]? = some (119, ⟨6, bitmap (.setbit binary 8 1), .ok (.integer 0)⟩) ∧
    (batch.occurrences replies)[7]? = some (122, ⟨7, bitmap (.setbit binary 8 1), .ok (.integer 1)⟩) := by cbv

theorem fifoOccurrences :
    execReplyAt (.ok (.bulk payload)) multiSlot.id = .multiOK ∧
      (∀ slot ∈ queueSlots, execReplyAt (.ok (.bulk payload)) slot.id = .queued) ∧
      execReplyAt (.ok (.bulk payload)) execSlot.id = .exec replies ∧
      (batch.occurrences replies).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
      ∃ after, State.Legal (WireHistory.Bitmaps.Extended.atomic limits) empty
        ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic limits) after
          (serialLog (execHistory (.ok (.bulk payload))).reply [readCall]) ending := by
  have source := (decodeClient_iff transaction ⟨[], some batch, []⟩).mp queuedSlots.1
  obtain ⟨multi, queued, exec, before, after, first, ids, requests, observed, fifo, tail⟩ :=
    replay_exec (log := transaction) (batch := batch) (front := [])
      (back := serialLog (execHistory (.ok (.bulk payload))).reply [readCall]) (replies := replies)
      (List.mem_cons_self ..) rfl source execBothOrders.2
  change empty = before at first
  exact ⟨multi, queued, exec, ids, requests, observed, after, first.symm ▸ fifo, tail⟩

open BitmapArgv.Extended (Error)
private abbrev Boundary := Bytes × Error × Except String Data.Reply

private def wrongArity (name : String) : Except String Data.Reply :=
  .error s!"ERR wrong number of arguments for '{name}' command"

private def syntaxError : Except String Data.Reply := .error "ERR syntax error"
private def numberError : Except String Data.Reply := .error "ERR value is not an integer or out of range"
private def sourceError (op : String) : Except String Data.Reply :=
  .error s!"ERR BITOP {op} must be called with at least two source keys."

private def tooManySources := ascii "BITOP NOT out k k\r\n"
private def notError : Except String Data.Reply :=
  .error "ERR BITOP NOT must be called with a single source key."

private def boundaries : List Boundary :=
  [(ascii "BITPOS k\r\n", .wrongArity .bitpos, wrongArity "bitpos"),
   (ascii "BITPOS k 1 0 BIT\r\n", .rangeInteger, numberError),
   (ascii "BITPOS k 1 0 0 BYTE extra\r\n", .posSyntax, syntaxError),
   (ascii "BITPOS k 1 0 0 WHAT\r\n", .posSyntax, syntaxError),
   (ascii "BITPOS k 1 0 bad WHAT\r\n", .posSyntax, syntaxError),
   (ascii "BITPOS k +1\r\n", .bitInteger, numberError),
   (ascii "BITPOS k 01\r\n", .bitInteger, numberError),
   (ascii "BITPOS k 1 -0\r\n", .rangeInteger, numberError),
   (ascii "BITPOS k 9223372036854775808\r\n", .bitInteger, numberError),
   (ascii "BITPOS k 1 0 -9223372036854775809\r\n", .rangeInteger, numberError),
   (ascii "*3\r\n$6\r\nBITPOS\r\n$1\r\nk\r\n$2\r\n" ++ [0x31, 0] ++ ascii "\r\n",
     .bitInteger, numberError),
   (ascii "*6\r\n$6\r\nBITPOS\r\n$1\r\nk\r\n$1\r\n1\r\n$1\r\n0\r\n$1\r\n0\r\n$5\r\nbIt" ++
      [0, 0xff] ++ ascii "\r\n",
     .posSyntax, .ok (.integer 0)),
   (ascii "BITOP OR out\r\n", .wrongArity .bitop, wrongArity "bitop"),
   (ascii "BITOP WHAT out k\r\n", .opSyntax, syntaxError),
   (tooManySources, .sourceCount .not, notError),
   (ascii "BITOP diff out k\r\n", .sourceCount .diff, sourceError "DIFF"),
   (ascii "BITOP DIFF1 out k\r\n", .sourceCount .diff1, sourceError "DIFF1"),
   (ascii "BITOP ANDOR out k\r\n", .sourceCount .andor, sourceError "ANDOR"),
   (ascii "*4\r\n$5\r\nBITOP\r\n$4\r\noR" ++ [0, 0xff] ++ ascii "\r\n$3\r\nout\r\n$7\r\nmissing\r\n",
     .opSyntax, .ok (.integer 0))]

private def followup := ascii "GET k\r\n"

set_option maxHeartbeats 2000000 in
theorem rejectionBoundaries :
    ∀ item ∈ boundaries,
      WireHistory.Bitmaps.Extended.decodeFrame (item.1 ++ followup) =
        .ok (.error (.inr item.2.1), followup) := by
  simp only [boundaries, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | exact List.forall_mem_nil _ | cbv

theorem framingAndExecRejection :
    WireHistory.Bitmaps.Extended.decodeFrame (ascii "*3\r\n$6\r\nBITPOS\r\n") = .error .incomplete ∧
    decodeClient ⟨0, multiBytes ++ tooManySources ++ execBytes,
      .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨200, 4, 5⟩ []⟩ = none := by
  constructor <;> cbv

theorem excludedRoutes :
    ["BITFIELD", "BITFIELD_RO", "BITRANGEINTARRAY", "BITCONVERT", "BITROAROP"].all
      (fun name => (BitmapArgv.Extended.decode [ascii name]).isNone &&
        (WireHistory.Bitmaps.Extended.decode [ascii name]).toOption.isNone) = true := by cbv

/-- Command context distinguishes BITPOS's domain error from SETBIT's error. -/
public def probeOperations : List (Bytes × Request × Response) :=
  operations.map fun call => (call.bytes, call.request, call.reply)

public def probeControls : Bytes × Bytes × Bytes := (multiBytes, execBytes, readBytes)

public def probeObservers : Response × Response := (.ok .null, .ok (.bulk payload))

public def probeStore : List (Key × Option Data.Value) :=
  [binary, out, listKey, clip, combined, single, copyKey, [], absent].map fun key => (key, ending key)

public def probeBoundaries : List (Bytes × Except String Data.Reply) :=
  boundaries.map fun (bytes, _, reply) => (bytes ++ followup, reply)

public def probeRejectedExec : Bytes × Except String Data.Reply :=
  (multiBytes ++ tooManySources ++ execBytes ++ followup, notError)

end Silmaril.Servers.Redis.WireExec.Bitmaps.Extended
