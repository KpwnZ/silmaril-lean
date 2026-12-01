module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Clocked.Thms
meta import Silmaril.Servers.Redis.WireExec.Clocked.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Limits Reply Store)
open Silmaril.Servers.Redis.Data.ClockedStore (Database Error Response)
open Silmaril.Servers.Redis.ListArgv (ascii)
open Silmaril.Servers.Redis.Lifetime (Millis maxMillis)
open Silmaril.Servers.Redis.WireExec (FrameReply ClientLog)
open Silmaril.Servers.Redis.WireExec.Clocked (runWire Observation)
open Silmaril.Servers.Redis.WireHistory (Slot)
open Silmaril.Servers.Redis.WireHistory.Clocked (Schedule)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk value => .ok (bulk value)
  | .array replies => do return toJson (← replies.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error error =>
    let name := match error with
      | .data .wrongType => "wrongType"
      | .data .stringTooLarge => "stringTooLarge"
      | .integerOutOfRange => "integerOutOfRange"
      | _ => ""
    if name.isEmpty then .error s!"unexpected fixture error {repr error}"
    else .ok (Json.mkObj [("handlerError", toJson name)])

private def frameReplyJson : FrameReply Error → Except String Json
  | .multiOK => .ok (.str "OK")
  | .queued => .ok (.str "QUEUED")
  | .command reply => responseJson reply
  | .exec replies => do return toJson (← replies.mapM responseJson)

private def relativeMs : Nat := 60000

private def short := ascii "short"
private def stale := ascii "stale"
private def kept := ascii "kept"
private def fresh := ascii "fresh"
private def second := ascii "second"

private def initial (deadline : Millis) : Database :=
  [stale, kept].foldl (fun db key => db.write key (some ⟨.string (ascii "old"), some deadline⟩))
    (Database.ofStore ⟨0, by decide⟩ Store.empty)

private def inlineFrame (command : String) : Bytes := ascii (command ++ "\r\n")

private def resp (argv : List Bytes) : Bytes :=
  ascii s!"*{argv.length}\r\n" ++ argv.flatMap fun arg => ascii s!"${arg.length}\r\n" ++ arg ++ ascii "\r\n"

private def fifo : List Bytes :=
  [
    inlineFrame s!"PEXPIRE fresh {relativeMs}",
    inlineFrame "PEXPIRETIME fresh",
    inlineFrame "PEXPIRE fresh bad",
    inlineFrame "APPEND fresh !",
    inlineFrame "LPOP fresh",
    inlineFrame "PTTL fresh",
    resp [ascii "SET", second, [0, 255, 13, 10]],
    inlineFrame s!"PEXPIRE second {relativeMs}",
    inlineFrame "PEXPIRETIME second",
    inlineFrame "GET fresh",
    inlineFrame "ZMSCORE missing a b",
    inlineFrame "SETRANGE stale 536870912 x",
    inlineFrame "SET short x",
    inlineFrame "PEXPIRE short 500",
    inlineFrame "TTL short",
    inlineFrame "PTTL short",
    inlineFrame "DEL short"
  ]

private def txFrames : List Bytes := inlineFrame "MuLtI" :: fifo ++ [inlineFrame "ExEc", inlineFrame "GET fresh"]
private def peerFrame := inlineFrame "SET fresh value"
private def execId := fifo.length + 1
private def peerId := txFrames.length

private def slot (id : Nat) : Slot := ⟨id, id, 100 + id⟩

private def clients : List ClientLog :=
  [⟨0, txFrames.flatten, .transaction [] (slot 0)
      ((List.range fifo.length).map (fun i => slot (i + 1))) (slot execId) [slot (execId + 1)]⟩,
   ⟨1, peerFrame, .commands [slot peerId]⟩]

private def schedule (now : Millis) : Schedule :=
  List.replicate 4 (.call 0) ++ [.call (txFrames.length - 4)] ++
    List.replicate (fifo.length - 3) (.call 0) ++ [.advance now, .call 0, .call 0]

/-- The live checker uses DBSIZE for overdue retention and queries only the
stable keys. In-EXEC queries observe intermediate values and deadlines. -/
private def stableEntries (db : Database) : Except String Json := do
  let entries ← [fresh, second, short].mapM fun key => do
    let (value, deadline) ← match db.entries key with
      | none => pure (Json.null, (-2 : Int))
      | some ⟨.string bytes, expires⟩ =>
        pure (Json.mkObj [("string", octets bytes)], expires.elim (-1) (fun when => when.val))
      | some _ => throw "unexpected fixture value"
    return Json.mkObj [("key", octets key), ("value", value), ("deadline", toJson deadline)]
  return toJson entries

private def count (db : Database) : Nat :=
  ([fresh, second, short, stale, kept].filter fun key => (db.entries key).isSome).length

private def frameJson (step : Observation) : Except String (Option Json) := do
  let .call call := step.event | return none
  let some reply := step.reply | throw "missing frame reply"
  let some bytes := (txFrames ++ [peerFrame])[call.id]? | throw "unknown frame ID"
  return some (Json.mkObj [("id", toJson call.id), ("client", toJson call.client),
    ("frame", octets bytes), ("reply", ← frameReplyJson reply), ("stable", ← stableEntries step.after),
    ("dbsize", toJson (count step.after))])

private def fixture (deadline snapshot : Millis) : Except String Json := do
  let some (steps, db) := runWire Limits.default (initial deadline) clients (schedule snapshot)
    | throw "fixture rejected by framed EXEC replay"
  return Json.mkObj [("execId", toJson execId), ("snapshotSlot", toJson (1 : Nat)),
    ("relativeMs", toJson relativeMs), ("steps", toJson ((← steps.mapM frameJson).filterMap id)),
    ("final", Json.mkObj [("stable", ← stableEntries db), ("dbsize", toJson (count db))])]

private def timeArgument (argument : String) : Option Millis := do
  let val ← argument.toNat?
  if h : val ≤ maxMillis then some ⟨val, h⟩ else none

public def main (args : List String) : IO Unit := do
  let [deadline, snapshot] := args | throw (IO.userError "expected stale deadline and EXEC snapshot")
  let some deadline := timeArgument deadline | throw (IO.userError "invalid stale deadline")
  let some snapshot := timeArgument snapshot | throw (IO.userError "invalid EXEC snapshot")
  match fixture deadline snapshot with
  | .ok report => IO.println report.compress
  | .error reason => throw (IO.userError reason)
