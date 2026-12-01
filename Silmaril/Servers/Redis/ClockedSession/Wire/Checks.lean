module

import Silmaril.Servers.Redis.ClockedSession.Wire.Thms
meta import Silmaril.Servers.Redis.ClockedSession.Wire.Defs

namespace Silmaril.Servers.Redis.ClockedSession.Wire

open ListArgv (ascii)
open Data (Limits)
open Lifetime (Millis)
open WireHistory (Slot)
open WireExec (ClientLog)

private def limits := Limits.default
private def t1000 : Millis := ⟨1000, by decide⟩
private def t2000 : Millis := ⟨2000, by decide⟩
private def t3001 : Millis := ⟨3001, by decide⟩

private def slot (position : Nat) : Slot := ⟨1000 - position, position, 1000 + position⟩
private def slots (start size : Nat) : List Slot := (List.range size).map fun i => slot (start + i)

private def dataReply (reply : Data.Reply) : HandlerReply := .session (.data (.ok reply))
private def bulk (value : String) : HandlerReply := dataReply (.bulk (ascii value))
private def integer (n : Int) : HandlerReply := dataReply (.integer n)

private def handlerEq : HandlerReply → HandlerReply → Bool
  | .session (.data (.ok a)), .session (.data (.ok b)) => a == b
  | .session (.data (.error a)), .session (.data (.error b)) => decide (a = b)
  | .session (.error a), .session (.error b) => decide (a = b)
  | .handlerError a, .handlerError b => decide (a = b)
  | .session (.bulk a), .session (.bulk b) => a == b
  | .session .ok, .session .ok | .session .pong, .session .pong => true
  | _, _ => false

private def replyEq : Option FrameReply → Option FrameReply → Bool
  | some (.immediate a), some (.immediate b) => handlerEq a b
  | some (.exec a), some (.exec b) => a.isEqv b handlerEq
  | some .ok, some .ok | some .queued, some .queued | none, none => true
  | _, _ => false

private def selected (s : Server) (client : Nat) : Nat := (s.session.connections client).db

private def entry (s : Server) (db : Nat) (key : String) : Option Data.ClockedStore.Entry :=
  (s.database db).bind (fun data => data.entries (ascii key))

private def retained (s : Server) (db : Nat) (key value : String) (deadline : Option Nat) : Bool :=
  match entry s db key with
  | some ⟨.string bytes, expires⟩ => bytes == ascii value && expires.map (·.val) == deadline
  | _ => false

private def metadata (s : Slot) : Nat × Nat × Nat := (s.id, s.invoked, s.returned)

private def fromQueue (obs : Observation) (client : Nat) (expected : List Slot) : Bool :=
  obs.slots.all (fun item => item.origin.client == client) &&
    obs.slots.map (metadata ∘ WireExec.Clocked.frameSlot ∘ ExecutedSlot.origin) == expected.map metadata

private def initial : Server :=
  let s := Server.empty t1000
  let seeded : List (String × Nat × Millis) :=
    [("zero", 0, ⟨4000000000000, by decide⟩), ("one", 1, ⟨4000000001000, by decide⟩)]
  let session := seeded.foldl
    (fun old (value, db, deadline) =>
      old.write db fun key =>
        if key = ascii "k" then
          some ⟨.string (ascii value), some deadline⟩
        else none) s.session
  { s with session }

/-- Projection of the pinned 18-slot probe onto the 15 modeled handlers.
TIME and DEBUG SLEEP supply the snapshot calibration in the probe. -/
private def timedClient : ClientLog :=
  ⟨4, ascii ("mUlTi\r\nGET k\r\nPEXPIRE txn 600000\r\nPEXPIRETIME txn\r\nPEXPIRE short 500\r\n" ++
      "SELECT 1\r\nGET k\r\nSELECT bad\r\nSELECT 2147483648\r\nSELECT 16\r\n" ++
      "PEXPIRE txn 600000\r\nPEXPIRETIME txn\r\nSET after db1\r\nSELECT 0\r\nPTTL short\r\n" ++
      "SELECT 1\r\nEXEc\r\nGET after\r\n"),
    .transaction [] (slot 0) (slots 1 15) (slot 16) [slot 17]⟩

private def timedPeer : ClientLog :=
  ⟨9, ascii "SELECT 1\r\nGET after\r\nSET txn one\r\nGET after\r\nPEXPIRETIME txn\r\n",
    .commands (slots 20 5)⟩

private def timedObserver : ClientLog :=
  ⟨12, ascii "SET txn zero\r\nSET short short\r\nGET after\r\nPTTL short\r\nPEXPIRETIME txn\r\n",
    .commands (slots 30 5)⟩

private def timedSchedule : Schedule :=
  .call 18 :: List.replicate 16 (.call 0) ++
    [.call 2, .call 5, .call 5, .call 2, .advance t2000, .call 0, .call 0, .call 0,
      .call 1, .advance t3001, .call 1, .call 1, .call 0]

#guard match runWire limits initial [timedClient, timedPeer, timedObserver] timedSchedule with
  | some (log, final) => Id.run do
    let firstSelect :: multi :: _ := log | return false
    let enqueued := (log.drop 2).take 15
    let [peerRead, _, _, _, advance, exec, aRead, bRead, cRead, later, ttl, cDeadline, bDeadline] := log.drop 17
      | return false
    let [_, set0, _, setShort, select1, _, bad, overflow, absent, set1, _, write, select0, _, last] :=
      exec.slots | return false
    let expected := [bulk "zero", integer 1, integer 602000, integer 1, .session .ok,
      bulk "one", .handlerError .invalidSelectInteger, .handlerError .selectIntegerOutOfRange,
      .session (.error .databaseOutOfRange), integer 1, integer 602000, dataReply .ok,
      .session .ok, integer 500, .session .ok]
    return
      replyEq firstSelect.reply (some (.immediate (.session .ok))) && replyEq multi.reply (some .ok) &&
      enqueued.all (fun o => replyEq o.reply (some .queued) && selected o.after.server 4 == 0) &&
      replyEq peerRead.reply (some (.immediate (dataReply .null))) &&
      replyEq exec.reply (some (.exec expected)) &&
      (exec.slots.map ExecutedSlot.reply).isEqv expected handlerEq &&
      fromQueue exec 4 (slots 1 15) &&
      advance.reply.isNone && exec.slots.all (fun op => op.after.now.val == 2000) &&
      retained set0.after 0 "txn" "zero" (some 602000) &&
      retained set0.after 1 "txn" "one" none &&
      retained setShort.after 0 "short" "short" (some 2500) &&
      [select1, bad, overflow, absent, set1, write, last].all (fun op => selected op.after 4 == 1) &&
      selected select0.after 4 == 0 &&
      replyEq aRead.reply (some (.immediate (bulk "db1"))) &&
      replyEq bRead.reply (some (.immediate (bulk "db1"))) &&
      replyEq cRead.reply (some (.immediate (dataReply .null))) &&
      retained later.after.server 0 "short" "short" (some 2500) &&
      replyEq ttl.reply (some (.immediate (integer (-2)))) &&
      replyEq cDeadline.reply (some (.immediate (integer 602000))) &&
      replyEq bDeadline.reply (some (.immediate (integer 602000))) &&
      [4, 9, 12].map (selected final.server) == [1, 1, 0] &&
      retained final.server 0 "txn" "zero" (some 602000) &&
      retained final.server 1 "txn" "one" (some 602000) &&
      retained final.server 0 "k" "zero" (some 4000000000000) &&
      retained final.server 1 "k" "one" (some 4000000001000) &&
      retained final.server 1 "after" "db1" none &&
      (entry final.server 0 "after").isNone && (entry final.server 0 "short").isNone
  | none => false

private def pairedA : ClientLog :=
  ⟨4, ascii ("SELECT 0\r\nMULTI\r\nSELECT 1\r\nSET paired a1\r\nPING one two\r\n" ++
      "*2\r\n$4\r\nECHO\r\n$5\r\nhello\r\nPING\r\nEXEC\r\nGET paired\r\n"),
    .transaction [slot 40] (slot 41) (slots 42 5) (slot 47) [slot 48]⟩

private def pairedB : ClientLog :=
  ⟨9, ascii "SELECT 0\r\nMULTI\r\nSET paired peer0\r\nGET paired\r\nPING message\r\nEXEC\r\nGET paired\r\n",
    .transaction [slot 50] (slot 51) (slots 52 3) (slot 55) [slot 56]⟩

private def pairedC : ClientLog :=
  ⟨12, ascii "GET paired\r\nGET paired\r\n", .commands (slots 60 2)⟩

private def pairedIndices := [0, 8, 0, 0, 6, 6, 0, 5, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0]
private def pairedSchedule : Schedule := pairedIndices.map Event.call

-- The independent probe opens both queues before either EXEC. Each queue has
-- a distinct set of frame IDs, and C reads DB0 between the two EXECs.
#guard match runWire limits (Server.empty t1000) [pairedA, pairedB, pairedC] pairedSchedule with
  | some (log, final) => Id.run do
    let [a, cBefore, b, aRead, bRead, cRead] := log.drop 12 | return false
    let replyA := [.session .ok, dataReply .ok, .handlerError .pingWrongArity,
      .session (.bulk (ascii "hello")), .session .pong]
    let replyB := [dataReply .ok, bulk "peer0", .session (.bulk (ascii "message"))]
    return
      (log.filterMap (call? ∘ Observation.event)).map Invocation.id ==
        [40, 50, 41, 42, 51, 52, 43, 53, 44, 45, 46, 54, 47, 60, 55, 48, 56, 61].map
          (1000 - ·) &&
      (log.map Observation.reply).isEqv
        ([some (.immediate (.session .ok)), some (.immediate (.session .ok)), some .ok, some .queued,
          some .ok] ++ List.replicate 7 (some .queued) ++
          [some (.exec replyA), some (.immediate (dataReply .null)), some (.exec replyB),
            some (.immediate (bulk "a1")), some (.immediate (bulk "peer0")),
            some (.immediate (bulk "peer0"))]) replyEq &&
      fromQueue a 4 (slots 42 5) && fromQueue b 9 (slots 52 3) &&
      (a.after.pending 4).isNone &&
      ((a.after.pending 9).map (fun fifo => fifo.reverse.map Invocation.id)) ==
        some ((slots 52 3).map Slot.id) &&
      (final.pending 9).isNone &&
      replyEq cBefore.reply (some (.immediate (dataReply .null))) &&
      replyEq aRead.reply (some (.immediate (bulk "a1"))) &&
      replyEq bRead.reply (some (.immediate (bulk "peer0"))) &&
      replyEq cRead.reply (some (.immediate (bulk "peer0"))) &&
      [4, 9, 12].map (selected final.server) == [1, 0, 0] &&
      retained final.server 1 "paired" "a1" none &&
      retained final.server 0 "paired" "peer0" none
  | none => false

private def dirtyControl : ClientLog :=
  ⟨12, ascii "MULTI\r\nSET excluded never\r\nSELECT\r\nEXEC\r\n",
    .transaction [] (slot 0) (slots 1 2) (slot 3) []⟩

#guard (runWire limits initial [dirtyControl] (List.replicate 4 (.call 0))).isNone
#guard (runWire limits initial [timedClient] (.call 1 :: List.replicate 17 (.call 0))).isNone
#guard (runWire limits initial [timedClient, { timedObserver with layout := .commands (slots 0 5) }]
  (List.replicate 23 (.call 0))).isNone
#guard (decodeClient limits { timedClient with bytes := timedClient.bytes ++ ascii "PING\r\n" }).isNone
#guard (runWire limits initial [] [.advance ⟨999, by decide⟩]).isNone
#guard (decodeClient ⟨4⟩ ⟨0, ascii "ECHO abcde\r\n", .commands [slot 0]⟩).isNone

-- An explicit sample at deadline equality is scoped to its named DB.
#guard match runWire limits (Server.init t1000 2 (fun _ => some ⟨.string [], some t2000⟩)) []
    [.advance t2000, .sample 1 (ascii "k")] with
  | some ([advance, sample], final) =>
    retained advance.after.server 1 "k" "" (some 2000) && sample.reply.isNone &&
    (entry final.server 1 "k").isNone && retained final.server 0 "k" "" (some 2000)
  | _ => false

end Silmaril.Servers.Redis.ClockedSession.Wire
