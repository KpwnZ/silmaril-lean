module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Keyspace.Checks
meta import Silmaril.Servers.Redis.WireExec.Keyspace.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec (FrameReply)
open Silmaril.Servers.Redis.WireExec.Keyspace (probeFrames probeStore probeBoundaries)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .status text => .ok (.str text)
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (Json.mkObj [("bulk", octets bytes)])
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType => .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .error .noSuchKey => .ok (errorJson "ERR no such key")
  | .error .sameObject => .ok (errorJson "ERR source and destination objects are the same")
  | .error error => .error s!"unexpected fixture error {repr error}"

private def frameJson : FrameReply → Except String Json
  | .multiOK => .ok (.str "OK")
  | .queued => .ok (.str "QUEUED")
  | .command reply => responseJson reply
  | .exec replies => do return toJson (← replies.mapM responseJson)

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some _ => .error "unexpected fixture final value type"

private def fixture : Except String Json := do
  let cases ← probeFrames.mapM fun (bytes, replies) => do
    return Json.mkObj [("bytes", octets bytes), ("replies", toJson (← replies.mapM frameJson))]
  let store ← probeStore.mapM fun (key, value) => do return [octets key, ← valueJson value]
  let boundary ← probeBoundaries.mapM fun (bytes, first, followup) => do
    let first ← match first with
      | .ok reply => replyJson reply
      | .error message => pure (errorJson message)
    return Json.mkObj [("bytes", octets bytes), ("replies", toJson [first, ← replyJson followup])]
  return Json.mkObj [("cases", toJson cases), ("store", toJson store), ("boundary", toJson boundary)]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
