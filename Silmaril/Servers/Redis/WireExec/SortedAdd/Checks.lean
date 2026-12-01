module

public import Silmaril.Servers.Redis.WireExec.SortedAdd.Defs
import Silmaril.Servers.Redis.WireExec.SortedAdd.Thms
import Silmaril.Servers.Redis.WireHistory.SortedAdd.Thms
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.Sets.Defs
import all Init.Data.Int.Repr
import all Init.Data.Repr

namespace Silmaril.Servers.Redis.WireExec.SortedAdd

open Data.AdmissibleHistory (Completed serialLog)
open Data.SortedSets (Entry Score SortedSet)
open Data.TypedExec (batchLog)
open ListArgv (ascii)
open WireHistory (Slot)
open WireHistory.SortedAdd (ofSortedSet response)

set_option maxRecDepth 6000

private def key : Key := [0, 255]
private def missing := ascii "missing"
private def text := ascii "text"
private def pool := ascii "pool"
private def a := ascii "a"
private def b := ascii "b"
private def two : Score := ⟨0x4000000000000000, by decide, by decide⟩
private def three : Score := ⟨0x4008000000000000, by decide, by decide⟩
private def edge : Score := ⟨0xc340000000000000, by decide, by decide⟩

private def initial : Data.Store :=
  (Data.Store.empty.setString text (ascii "abc")).write pool
    (some (.memberSet ⟨[a, b], by decide, by decide⟩))

private def added : Data.Store :=
  initial.write key (some (.sortedSet ⟨[⟨[255], edge⟩, ⟨[], two⟩], by decide, by decide⟩))

private def updated : Data.Store :=
  added.write key (some (.sortedSet ⟨[⟨[], three⟩, ⟨[255], edge⟩], by decide, by decide⟩))

private def removed : Data.Store :=
  updated.write key (some (.sortedSet ⟨[⟨[], three⟩], by decide, by decide⟩))

private def sampled (chooseB : Bool) : Bytes := if chooseB then b else a
private def final (chooseB : Bool) : Data.Store :=
  removed.write pool (some (.memberSet ⟨[sampled (!chooseB)], by simp, by simp⟩))

private def config : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩
private def sparseMaxBytes := 3000

private def line (value : String) : Bytes := ascii (value ++ "\r\n")
private def frame (argv : List Bytes) : Bytes :=
  line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private abbrev setRequest (command : Data.Sets.Command) : Request :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (WireHistory.ofSet command)))))))))

private structure Operation where
  slot : Slot
  bytes : Bytes
  request : Request
  reply : Response

private def popReply (chooseB : Bool) : Data.Response := .ok (.array [.bulk (sampled chooseB)])

private def operations (chooseB : Bool) : List Operation :=
  [⟨⟨71, 2, 3⟩, line "zAdD \"\\x00\\xff\" CH 0 \"\" 2 \"\" 2 \"\" -9007199254740992 \"\\xff\"",
     ofSortedSet (.zadd key { ch := true } (0, []) [(two.bits, []), (two.bits, []), (edge.bits, [255])]),
     .ok (.integer 3)⟩,
   ⟨⟨13, 4, 5⟩, frame [ascii "ZADD", key, ascii "XX", ascii "GT", ascii "CH", ascii "1", [], ascii "5", [0]],
     ofSortedSet (.zadd key { xx := true, gt := true, ch := true } (0x3ff0000000000000, [])
       [(0x4014000000000000, [0])]), .ok (.integer 0)⟩,
   ⟨⟨42, 6, 7⟩, frame [ascii "ZADD", key, ascii "xX", ascii "cH", ascii "gT", ascii "3", []],
     ofSortedSet (.zadd key { xx := true, ch := true, gt := true } (three.bits, []) []), .ok (.integer 1)⟩,
   ⟨⟨19, 8, 9⟩, frame [ascii "ZCOUNT", key, ascii "-9007199254740992", ascii "2"],
     ofSortedSet (.zcount key ⟨edge, false⟩ ⟨two, false⟩), .ok (.integer 1)⟩,
   ⟨⟨56, 10, 11⟩, line "ZADD text NX XX GT 0 x",
     ofSortedSet (.zadd text { nx := true, xx := true, gt := true } (0, ascii "x") []),
     response (.error .zaddNXAndXX)⟩,
   ⟨⟨38, 12, 13⟩, line "ZADD text 0 x",
     ofSortedSet (.zadd text {} (0, ascii "x") []), response (.error .wrongType)⟩,
   ⟨⟨23, 14, 15⟩, frame [ascii "zMsCoRe", key, [255], missing, [], [255], missing],
     ofSortedSet (.zmscore key [255] [missing, [], [255], missing]),
     .ok (.array [.score edge, .null, .score three, .score edge, .null])⟩,
   ⟨⟨24, 16, 17⟩, frame [ascii "ZREM", key, [255]], ofSortedSet (.zrem key [255] []), .ok (.integer 1)⟩,
   ⟨⟨97, 18, 19⟩, line "lcs text text LEN", .inr (.len text text), .ok (.integer 3)⟩,
   ⟨⟨61, 20, 21⟩, line "SPOP pool 1", setRequest (.spop pool (some 1)), response (popReply chooseB)⟩]

private def slots := (operations false).map Operation.slot
private def bytes := (operations false).flatMap Operation.bytes
private def calls := (operations false).map fun op => invoke 0 op.slot op.request
private def replies (chooseB : Bool) := (operations chooseB).map Operation.reply
private def replyAt (chooseB : Bool) (id : Nat) : Response :=
  (((operations chooseB).find? fun op => op.slot.id == id).map Operation.reply).getD (.ok .null)
private def plain : WireHistory.ClientLog := ⟨0, bytes, slots⟩

private def multi : Slot := ⟨6, 0, 1⟩
private def exec : Slot := ⟨8, 22, 23⟩
private def multiBytes := line "mUlTi"
private def execBytes := frame [ascii "eXeC"]
private def batch : Batch Request := ⟨multi, calls, exec⟩
private def tx : ClientLog := ⟨0, multiBytes ++ bytes ++ execBytes, .transaction [] multi slots exec []⟩
private def txReply (chooseB : Bool) (id : Nat) : FrameReply :=
  if id = multi.id then .multiOK else if id = exec.id then .exec (replies chooseB) else .queued
private def txHistory (chooseB : Bool) : Completed Action ActionReply :=
  ⟨[batch.call 0], FrameReply.actionReply ∘ txReply chooseB⟩

private abbrev handler := WireHistory.SortedAdd.atomic config sparseMaxBytes

private theorem fifoLegal (chooseB : Bool) :
    State.Legal handler initial (batchLog batch.fifo (replies chooseB)) (final chooseB) := by
  refine ⟨added, ?_, added, ?_, updated, ?_, updated, ?_, updated, ?_,
    updated, ?_, updated, ?_, removed, ?_, removed, rfl, final chooseB, ?_, rfl⟩
  rotate_left 8
  · refine ⟨_, ⟨_, ⟨popReply chooseB, ⟨[sampled chooseB], ?_⟩, rfl⟩, rfl⟩, ?_⟩
    all_goals cases chooseB <;> rfl
  all_goals exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩

/-- Both inherited SPOP choices replay with their corresponding full store,
including ZADD updates that depend on earlier occurrences. -/
theorem mixedUnbatchedReplay (chooseB : Bool) :
    WireHistory.SortedAdd.wireReplay config sparseMaxBytes initial [plain] (replyAt chooseB)
      (List.replicate slots.length 0) (serialLog (replyAt chooseB) calls, final chooseB) := by
  have completed : WireHistory.SortedAdd.complete config [plain] (replyAt chooseB) =
      some ⟨calls, replyAt chooseB⟩ := by cbv
  apply (WireHistory.SortedAdd.wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  have sameOps : State.opsHistory (serialLog (replyAt chooseB) calls) =
      State.opsHistory (batchLog batch.fifo (replies chooseB)) := by cases chooseB <;> rfl
  refine ⟨calls, rfl, rfl, ?_⟩
  rw [sameOps]
  obtain ⟨_, first, _, second, _, third, _, fourth, _, fifth, _, sixth, _, seventh, _, eighth, _, ninth, _, tenth, rfl⟩ := fifoLegal chooseB
  exact .cons first <| .cons second <| .cons third <| .cons fourth <|
    .cons fifth <| .cons sixth <| .cons seventh <| .cons eighth <| .cons ninth <| .cons tenth <| .nil _

theorem mixedExecReplay (chooseB : Bool) :
    wireReplay config sparseMaxBytes initial [tx] (txReply chooseB) [0]
      (serialLog (txHistory chooseB).reply (txHistory chooseB).calls, final chooseB) := by
  have completed : complete config [tx] (txReply chooseB) = some (txHistory chooseB) := by cases chooseB <;> cbv
  apply (wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  exact ⟨(txHistory chooseB).calls, rfl, rfl, .cons ⟨rfl, fifoLegal chooseB⟩ (.nil _)⟩

theorem mixedExecOccurrences (chooseB : Bool) :
    batch.queued.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots ∧
      (batch.occurrences (replies chooseB)).map Prod.fst = slots.map Slot.id ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.resp = replies chooseB := by
  have source := (decodeClient_iff config tx ⟨[], some batch, []⟩).mp (by cbv)
  obtain ⟨_, _, _, _, _, _, ids, _, observed, _, _⟩ :=
    replay_exec (log := tx) (batch := batch) (front := []) (back := []) (replies := replies chooseB)
      (List.mem_cons_self ..) rfl source (mixedExecReplay chooseB)
  exact ⟨queued_slots source, ids, observed⟩

private theorem appendFrame {bytes : Bytes} {result : Except WireHistory.SortedAdd.Error Request}
    (read : WireHistory.SortedAdd.decodeFrame config bytes = .ok (result, [])) (suffix : Bytes) :
    WireHistory.SortedAdd.decodeFrame config (bytes ++ suffix) = .ok (result, suffix) := by
  obtain ⟨wire, argv, frame, same, decoded⟩ := (WireHistory.SortedAdd.decodeFrame_iff ..).mp read
  rw [List.append_nil] at same
  exact (WireHistory.SortedAdd.decodeFrame_iff ..).mpr ⟨wire, argv, frame, congrArg (· ++ suffix) same, decoded⟩

theorem frameBoundaries (suffix : Bytes) :
    WireHistory.SortedAdd.decodeFrame config (line "ZADD key 0" ++ suffix) =
      .ok (.error (.inr .wrongArity), suffix) ∧
    WireHistory.SortedAdd.decodeFrame config (line "ZADD key cH 0 a -0 b" ++ suffix) =
      .ok (.error (.inr (.unsupportedScore 1)), suffix) ∧
    WireHistory.SortedAdd.decodeFrame config (frame [ascii "ZADD", [], ascii "9007199254740992", ascii "NX"] ++ suffix) =
      .ok (.ok (ofSortedSet (.zadd [] {} (0x4340000000000000, ascii "NX") [])), suffix) ∧
    WireHistory.SortedAdd.decodeFrame config (line "ZADD key INCR 0 a" ++ suffix) =
      .ok (.error (.inr .unsupportedIncr), suffix) := by
  exact ⟨appendFrame (by cbv) suffix, appendFrame (by cbv) suffix,
    appendFrame (by cbv) suffix, appendFrame (by cbv) suffix⟩

theorem rejectedQueue :
    decodeClient config ⟨0, multiBytes ++ line "ZADD key 0 a" ++ line "ZADD key 1 a NaN b" ++ execBytes,
      .transaction [] multi [⟨71, 2, 3⟩, ⟨13, 4, 5⟩] exec []⟩ = none := by cbv

public def probeControls : Bytes × Bytes := (multiBytes, execBytes)
public def probeOperations (chooseB : Bool) : List (Bytes × Response) :=
  (operations chooseB).map fun op => (op.bytes, op.reply)
public def probeStores (chooseB : Bool) : List (List (Key × Option Data.Value)) :=
  [initial, added, added, updated, updated, updated, updated, updated, removed, removed, final chooseB].map fun store =>
    [key, text, pool, missing].map fun name => (name, store name)

end Silmaril.Servers.Redis.WireExec.SortedAdd
