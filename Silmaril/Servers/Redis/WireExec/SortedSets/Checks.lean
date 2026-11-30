module

public import Silmaril.Servers.Redis.WireExec.SortedSets.Defs
import Silmaril.Servers.Redis.WireExec.SortedSets.Thms
import Silmaril.Servers.Redis.WireHistory.SortedSets.Thms
import Silmaril.Servers.Redis.Trace.Thms
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.Bitmaps.Defs
import all Silmaril.Servers.Redis.Data.Sets.Defs
import all Init.Data.Int.Repr
import all Init.Data.Repr
import all Init.Data.List.Sort.Basic

namespace Silmaril.Servers.Redis.WireExec.SortedSets

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.SortedSets (Entry Score SortedSet)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot)
open ListArgv (ascii)

private def binary : Key := [0, 0xff]
private def low := ascii "low"
private def top := ascii "top"
private def zeroByte : Bytes := [0]
private def highByte : Bytes := [255]
private def absent := ascii "absent"
private def wrong := ascii "wrong"
private def flipped := ascii "flipped"
private def pool := ascii "pool"
private def a := ascii "a"
private def b := ascii "b"

private def lowEntry : Entry := ⟨low, ⟨0xfff0000000000000, by decide, by decide⟩⟩
private def topEntry : Entry := ⟨top, ⟨0x7ff0000000000000, by decide, by decide⟩⟩
private def emptyEntry : Entry := ⟨[], ⟨0xc000000000000000, by decide, by decide⟩⟩
private def one : Score := ⟨0x3ff0000000000000, by decide, by decide⟩
private def zeroByteEntry : Entry := ⟨zeroByte, one⟩
private def highByteEntry : Entry := ⟨highByte, one⟩
private def singleton : SortedSet :=
  ⟨[⟨[], ⟨0, by decide, by decide⟩⟩], by decide, by decide⟩
private def seeded : SortedSet :=
  ⟨[topEntry, highByteEntry, emptyEntry, zeroByteEntry, lowEntry], by decide, by decide⟩
private def trimmed : SortedSet :=
  ⟨[topEntry, emptyEntry, zeroByteEntry, lowEntry], by decide, by decide⟩

private def initial : Data.Store :=
  let main := Data.Store.empty.write binary (some (.sortedSet seeded))
  let both := main.write [] (some (.sortedSet singleton))
  (both.setString wrong [0x80]).write pool (some (.memberSet ⟨[a, b], by decide, by decide⟩))

private def removed : Data.Store := initial.write binary (some (.sortedSet trimmed))
private def deleted : Data.Store := removed.write [] none
private def inverted : Data.Store := deleted.setString flipped [0x7f]
private def sample (chooseB : Bool) : Bytes := if chooseB then b else a
private def ending (chooseB : Bool) : Data.Store :=
  inverted.write pool (some (.memberSet ⟨[sample (!chooseB)], by simp, by simp⟩))

private def line (text : String) : Bytes := ascii (text ++ "\r\n")
private def frame (argv : List Bytes) : Bytes :=
  line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private abbrev sortedSet (request : Data.SortedSets.Command) : Request := .inr request
private abbrev bitmap (request : Data.Bitmaps.Command) : Request := .inl (.inr request)
private abbrev set (request : Data.Sets.Command) : Request := .inl (.inl (.inl (.inl (WireHistory.ofSet request))))

private structure Call where
  bytes : Bytes
  request : Request
  reply : Response

private def members (values : List Bytes) : Data.Reply := .array (values.map Data.Reply.bulk)
private def allMembers := [low, [], zeroByte, highByte, top]
private def card (key : Key) (count : Int) : Call :=
  ⟨frame [ascii "zCaRd", key], sortedSet (.zcard key), .ok (.integer count)⟩
private def range (key : Key) (start stop : Int) (rev : Bool) (values : List Bytes) : Call :=
  ⟨frame ([ascii "ZrAnGe", key, ascii (toString start), ascii (toString stop)] ++
      if rev then [ascii "rEv"] else []),
    sortedSet (.zrange key (.rank start stop) rev false), .ok (members values)⟩
private def repeated := frame [ascii "ZREM", binary, highByte, highByte, ascii "ghost"]

private def operations (chooseB : Bool) : List Call :=
  [card binary 5,
   range binary (-9223372036854775808) 9223372036854775807 false allMembers,
   range binary 1 (-2) true [highByte, zeroByte, []],
   ⟨frame [ascii "ZRANK", binary, highByte], sortedSet (.zrank binary highByte false), .ok (.integer 3)⟩,
   ⟨frame [ascii "ZREVRANK", binary, zeroByte], sortedSet (.zrevrank binary zeroByte false), .ok (.integer 2)⟩,
   ⟨line "ZRANK \"\\x00\\xff\" absent", sortedSet (.zrank binary absent false), .ok .null⟩,
   ⟨line "ZREVRANK absent a", sortedSet (.zrevrank absent a false), .ok .null⟩,
   card absent 0,
   ⟨line "ZREM absent a", sortedSet (.zrem absent a []), .ok (.integer 0)⟩,
   range absent 0 (-1) false [],
   range binary 0 (-9223372036854775808) false [],
   range binary 9223372036854775807 9223372036854775807 true [],
   range binary 3 1 true [],
   ⟨repeated, sortedSet (.zrem binary highByte [highByte, ascii "ghost"]), .ok (.integer 1)⟩,
   ⟨repeated, sortedSet (.zrem binary highByte [highByte, ascii "ghost"]), .ok (.integer 0)⟩,
   range binary (-2) (-1) false [zeroByte, top],
   ⟨frame [ascii "ZREM", [], []], sortedSet (.zrem [] [] []), .ok (.integer 1)⟩,
   card [] 0,
   ⟨line "ZRANK wrong a", sortedSet (.zrank wrong a false), .error .wrongType⟩,
   ⟨line "ZREM wrong a", sortedSet (.zrem wrong a []), .error .wrongType⟩,
   ⟨line "ZRANGE wrong 0 1", sortedSet (.zrange wrong (.rank 0 1) false false), .error .wrongType⟩,
   ⟨line "ZREVRANK wrong a", sortedSet (.zrevrank wrong a false), .error .wrongType⟩,
   ⟨line "ZCARD wrong", sortedSet (.zcard wrong), .error .wrongType⟩,
   ⟨line "BITOP NOT flipped wrong", bitmap (.bitop .not flipped wrong []), .ok (.integer 1)⟩,
   ⟨line "BITPOS flipped 0", bitmap (.bitpos flipped 0 .whole), .ok (.integer 0)⟩,
   ⟨line "SPOP pool 1", set (.spop pool (some 1)), .ok (members [sample chooseB])⟩]

private def limits : Limits := ⟨1048576⟩
/-- The same sample determines the counted pop reply and the entire next store. -/
theorem sampleCorrelation (chooseB : Bool) {next : Data.Store}
    (h : WireHistory.SortedSets.atomic limits inverted (set (.spop pool (some 1)))
      (.ok (members [sample chooseB])) next) : next = ending chooseB := by
  obtain ⟨choice, step⟩ := h
  change (Data.Sets.Internal.sample inverted pool [a, b] (some 1) true choice).map
    (fun (reply, store) => (Except.ok reply, store)) = some (.ok (members [sample chooseB]), next) at step
  unfold Data.Sets.Internal.sample at step
  split at step
  · simp only [Option.isSome_some, ite_true, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, Except.ok.injEq, members, Data.Reply.array.injEq, List.map_cons, List.map_nil] at step
    obtain ⟨head, tail, rfl, same, empty⟩ := List.map_eq_cons_iff.mp step.1
    have headEq := Data.Reply.bulk.inj same
    have tailEq := List.map_eq_nil_iff.mp empty
    subst head tail
    cases chooseB <;> exact step.2.symm
  · cases step

private def queueSlots : List Slot :=
  (operations false).mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def queuedBytes : Bytes := (operations false).flatMap Call.bytes
private def replies (chooseB : Bool) : List Response := (operations chooseB).map Call.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨200, 2 + 2 * (operations false).length, 5 + 2 * (operations false).length⟩
private def readSlot : Slot := ⟨300, execSlot.invoked + 1, execSlot.invoked + 2⟩
private def readBytes := frame [ascii "ZCARD", binary]
private def readRequest := sortedSet (.zcard binary)
private def multiBytes := ascii "mUlTi\r\n"
private def execBytes := ascii "*1\r\n$4\r\neXeC\r\n"

private def calls : History Request :=
  (queueSlots.zip (operations false)).map fun (slot, command) => invoke 0 slot command.request

private def observer : ClientLog := ⟨1, readBytes, .commands [readSlot]⟩
private def readCall : Invocation Action := invoke observer.client readSlot (.command readRequest)
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def transaction : ClientLog :=
  ⟨0, multiBytes ++ queuedBytes ++ execBytes, .transaction [] multiSlot queueSlots execSlot []⟩

private def responseAt (chooseB : Bool) (id : Nat) : Response :=
  ((queueSlots.zip (replies chooseB)).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def execReplyAt (chooseB : Bool) (observation : Response) (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id == execSlot.id then .exec (replies chooseB)
  else .command observation

private def execHistory (chooseB : Bool) (observation : Response) : Completed Action ActionReply :=
  ⟨[batch.call 0, readCall], FrameReply.actionReply ∘ execReplyAt chooseB observation⟩

private def unbatched : WireHistory.ClientLog := ⟨0, queuedBytes, queueSlots⟩
private def unbatchedHistory (chooseB : Bool) : Completed Request Response := ⟨calls, responseAt chooseB⟩

private theorem fifoLegal (chooseB : Bool) :
    State.Legal (WireHistory.SortedSets.atomic limits) initial (batchLog batch.fifo (replies chooseB))
      (ending chooseB) := by
  refine ⟨initial, rfl, initial, by cbv, initial, by cbv, initial, rfl, initial, rfl, initial, rfl,
    initial, rfl, initial, rfl, initial, rfl, initial, by cbv, initial, by cbv, initial, by cbv, initial, by cbv,
    removed, rfl, removed, rfl, removed, by cbv, deleted, rfl, deleted, rfl, deleted, rfl, deleted, rfl,
    deleted, rfl, deleted, rfl, deleted, rfl, inverted, rfl, inverted, rfl, ending chooseB,
    ⟨[sample chooseB], ?_⟩, rfl⟩
  cases chooseB <;> rfl

set_option maxHeartbeats 3000000 in
private theorem completed (chooseB : Bool) (observation : Response) :
    complete [transaction, observer] (execReplyAt chooseB observation) =
      some (execHistory chooseB observation) := by cbv

private def beforeReply : Response := .ok (.integer 5)
private def afterReply : Response := .ok (.integer 4)

/-- Each sample admits both observer orders, with a full store that retains the complementary member. -/
theorem execBothOrders (chooseB : Bool) :
    wireReplay limits initial [transaction, observer] (execReplyAt chooseB beforeReply) [1, 0]
      (serialLog (execHistory chooseB beforeReply).reply [readCall, batch.call 0], ending chooseB) ∧
    wireReplay limits initial [transaction, observer] (execReplyAt chooseB afterReply) [0, 0]
      (serialLog (execHistory chooseB afterReply).reply [batch.call 0, readCall], ending chooseB) := by
  constructor
  · apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
    exact ⟨_, rfl, rfl, .cons rfl (.cons ⟨rfl, fifoLegal chooseB⟩ (.nil _))⟩
  · apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
    refine ⟨_, rfl, rfl, .cons ⟨rfl, fifoLegal chooseB⟩ (.cons ?_ (.nil _))⟩
    cases chooseB <;> rfl

set_option maxHeartbeats 3000000 in
theorem unbatchedReplay (chooseB : Bool) :
    ∃ choices, WireHistory.SortedSets.wireReplay limits initial [unbatched] (responseAt chooseB) choices
      (serialLog (responseAt chooseB) calls, ending chooseB) := by
  apply (WireHistory.SortedSets.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory chooseB, ?_, calls, ?_, rfl, ?_, fifoLegal chooseB⟩
  · cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate (operations false).length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

set_option maxHeartbeats 3000000 in
theorem queuedSlots :
    decodeClient transaction = some ⟨[], some batch, []⟩ ∧
      batch.queued.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = queueSlots ∧
      (batch.call 0).id = execSlot.id := by
  constructor <;> cbv

theorem repeatedOccurrences (chooseB : Bool) :
    (batch.occurrences (replies chooseB))[13]? =
      some (140, ⟨13, sortedSet (.zrem binary highByte [highByte, ascii "ghost"]), .ok (.integer 1)⟩) ∧
    (batch.occurrences (replies chooseB))[14]? =
      some (143, ⟨14, sortedSet (.zrem binary highByte [highByte, ascii "ghost"]), .ok (.integer 0)⟩) ∧
    (batch.occurrences (replies chooseB))[19]? =
      some (158, ⟨19, sortedSet (.zrem wrong a []), .error .wrongType⟩) := by
  cases chooseB <;> cbv

theorem fifoOccurrences (chooseB : Bool) :
    execReplyAt chooseB afterReply multiSlot.id = .multiOK ∧
      (∀ slot ∈ queueSlots, execReplyAt chooseB afterReply slot.id = .queued) ∧
      execReplyAt chooseB afterReply execSlot.id = .exec (replies chooseB) ∧
      (batch.occurrences (replies chooseB)).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.resp = replies chooseB ∧
      ∃ after, State.Legal (WireHistory.SortedSets.atomic limits) initial
        ((batch.occurrences (replies chooseB)).map Prod.snd) after ∧
        State.Legal (atomic limits) after
          (serialLog (execHistory chooseB afterReply).reply [readCall]) (ending chooseB) := by
  have source := (decodeClient_iff transaction ⟨[], some batch, []⟩).mp queuedSlots.1
  obtain ⟨multi, queued, exec, before, after, first, ids, requests, observed, fifo, tail⟩ :=
    replay_exec (log := transaction) (batch := batch) (front := [])
      (back := serialLog (execHistory chooseB afterReply).reply [readCall]) (replies := replies chooseB)
      (List.mem_cons_self ..) rfl source (execBothOrders chooseB).2
  change initial = before at first
  exact ⟨multi, queued, exec, ids, requests, observed, after, first.symm ▸ fifo, tail⟩

open SortedSetArgv (Error)

private abbrev Boundary := Bytes × Error × Except String Data.Reply
private def wrongArity (name : String) : Except String Data.Reply :=
  .error s!"ERR wrong number of arguments for '{name}' command"
private def syntaxError : Except String Data.Reply := .error "ERR syntax error"
private def numberError : Except String Data.Reply := .error "ERR value is not an integer or out of range"
private def unsupportedRank := line "ZRANK absent a WiThScOrE"

private def boundaries : List Boundary :=
  [(line "ZCARD", .wrongArity .zcard, wrongArity "zcard"),
   (line "ZCARD absent extra", .wrongArity .zcard, wrongArity "zcard"),
   (line "ZREM absent", .wrongArity .zrem, wrongArity "zrem"),
   (line "ZRANK absent", .wrongArity .zrank, wrongArity "zrank"),
   (unsupportedRank, .wrongArity .zrank, .ok .nullArray),
   (line "ZRANK absent a WITHSCORE extra", .wrongArity .zrank, wrongArity "zrank"),
   (line "ZREVRANK absent", .wrongArity .zrevrank, wrongArity "zrevrank"),
   (line "ZREVRANK absent a WITHSCORE", .wrongArity .zrevrank, .ok .nullArray),
   (line "ZREVRANK absent a WITHSCORES", .wrongArity .zrevrank, syntaxError),
   (line "ZRANGE absent 0", .wrongArity .zrange, wrongArity "zrange"),
   (frame [ascii "ZRANGE", binary, ascii "0", ascii "0", ascii "WITHSCORES"],
     .rangeOptions, .ok (members [low, ascii "-inf"])),
   (frame [ascii "ZRANGE", binary, ascii "0", ascii "0", ascii "REV", ascii "WITHSCORES"],
     .rangeOptions, .ok (members [top, ascii "inf"])),
   (line "ZRANGE \"\\x00\\xff\" 1 1 BYSCORE", .rangeOptions, .ok (members [zeroByte, highByte])),
   (line "ZRANGE \"\" - + BYLEX", .rangeOptions, .ok (members [[]])),
   (line "ZRANGE \"\\x00\\xff\" 0 1 LIMIT 0 -1", .rangeOptions, .ok (members [low, []])),
   (line "ZRANGE absent 0 1 LIMIT 0 1", .rangeOptions,
     .error "ERR syntax error, LIMIT is only supported in combination with either BYSCORE or BYLEX"),
   (line "ZRANGE absent 0 1 REV REV", .rangeOptions, syntaxError),
   (line "ZRANGE absent bad 1 OTHER", .rangeOptions, syntaxError),
   (frame [ascii "ZRANGE", binary, ascii "0", ascii "0", ascii "rEV" ++ [0, 0xff]],
     .rangeOptions, .ok (members [top])),
   (line "ZRANGE absent +0 1", .rangeInteger, numberError),
   (line "ZRANGE absent 00 1", .rangeInteger, numberError),
   (line "ZRANGE absent 0 -0", .rangeInteger, numberError),
   (line "ZRANGE wrong 0 1.5", .rangeInteger, numberError),
   (line "ZRANGE absent -9223372036854775809 1", .rangeInteger, numberError),
   (line "ZRANGE absent 0 9223372036854775808 REV", .rangeInteger, numberError),
   (frame [ascii "ZRANGE", absent, [], ascii "1"], .rangeInteger, numberError),
   (frame [ascii "ZRANGE", absent, ascii "0" ++ [0], ascii "1"], .rangeInteger, numberError),
   (frame [ascii "ZRANGE", absent, ascii " 0", ascii "1"], .rangeInteger, numberError)]

private def boundaryMatches (item : Boundary) : Bool :=
  match WireHistory.SortedSets.decodeFrame (item.1 ++ readBytes) with
  | .ok (.error (.inr reason), rest) => reason == item.2.1 && rest == readBytes
  | _ => false

private theorem boundaryMatches_sound {item : Boundary} (h : boundaryMatches item = true) :
    WireHistory.SortedSets.decodeFrame (item.1 ++ readBytes) =
      .ok (.error (.inr item.2.1), readBytes) := by
  unfold boundaryMatches at h
  split at h
  · rename_i reason rest decoded
    obtain ⟨reasonEq, restEq⟩ := Bool.and_eq_true_iff.mp h
    rw [decoded, beq_iff_eq.mp reasonEq, beq_iff_eq.mp restEq]
  · cases h

set_option maxHeartbeats 3000000 in
theorem rejectionBoundaries :
    ∀ item ∈ boundaries,
      WireHistory.SortedSets.decodeFrame (item.1 ++ readBytes) =
        .ok (.error (.inr item.2.1), readBytes) := by
  have checked : boundaries.all boundaryMatches = true := by cbv
  intro item member
  exact boundaryMatches_sound (List.all_eq_true.mp checked item member)

theorem framingAndExecRejection :
    WireHistory.SortedSets.decodeFrame (ascii "*3\r\n$5\r\nZRANK\r\n") = .error .incomplete ∧
    decodeClient ⟨0, multiBytes ++ unsupportedRank ++ execBytes,
      .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨200, 4, 5⟩ []⟩ = none := by
  constructor <;> cbv

theorem excludedRoutes :
    let argv := [[ascii "ZADD", binary, ascii "1", highByte], [ascii "ZSCORE", binary, highByte],
      [ascii "ZMSCORE", binary, highByte], [ascii "ZCOUNT", binary, ascii "0", ascii "1"],
      [ascii "ZREVRANGE", binary, ascii "0", ascii "1"], [ascii "ZRANGE" ++ [0], binary, ascii "0", ascii "1"]]
    argv.all (fun args => (SortedSetArgv.decode args).isNone &&
      (WireHistory.SortedSets.decode args).toOption.isNone) = true := by cbv

public def probeOperations (chooseB : Bool) : List (Bytes × Response) :=
  (operations chooseB).map fun call => (call.bytes, call.reply)

public def probeControls : Bytes × Bytes × Bytes := (multiBytes, execBytes, readBytes)
public def probeObservers : Response × Response := (beforeReply, afterReply)

private def keys : List Key := [binary, [], wrong, pool, flipped, absent]
public def probeInitial : List (Key × Option Data.Value) := keys.map fun key => (key, initial key)
public def probeStore (chooseB : Bool) : List (Key × Option Data.Value) :=
  keys.map fun key => (key, ending chooseB key)

public def probeBoundaries : List (Bytes × Except String Data.Reply) :=
  boundaries.map fun (bytes, _, reply) => (bytes ++ readBytes, reply)

public def probeRejectedExec : Bytes := multiBytes ++ unsupportedRank ++ execBytes ++ readBytes

end Silmaril.Servers.Redis.WireExec.SortedSets
