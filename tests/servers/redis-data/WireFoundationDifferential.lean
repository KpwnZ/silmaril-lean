module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Foundation.Checks
meta import Silmaril.Servers.Redis.WireExec.Foundation.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec (FrameReply)
open Silmaril.Servers.Redis.WireExec.Foundation (probeFrames probeStore probeBoundaries)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (Json.mkObj [("bulk", octets bytes)])
  | .array replies => do return toJson (← replies.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType => .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .error .invalidInteger => .ok (errorJson "ERR value is not an integer or out of range")
  | .error error => .error s!"unexpected fixture error {repr error}"

private def frameJson : FrameReply → Except String Json
  | .multiOK => .ok (.str "OK")
  | .queued => .ok (.str "QUEUED")
  | .command reply => responseJson reply
  | .exec replies => do return toJson (← replies.mapM responseJson)

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.hash hash) => .ok (Json.mkObj [("hash",
      toJson (hash.entries.map fun (field, value) => [octets field, octets value]))])
  | some (.memberSet set) => .ok (Json.mkObj [("set", toJson (set.members.map octets))])
  | some _ => .error "unexpected fixture value type"

private def fixture : Except String Json := do
  let cases ← probeFrames.mapM fun (bytes, replies) => do
    return Json.mkObj [("bytes", octets bytes), ("replies", toJson (← replies.mapM frameJson))]
  let store ← probeStore.mapM fun (key, value) => do return [octets key, ← valueJson value]
  let boundary ← probeBoundaries.mapM fun (bytes, first, value) => do
    let first ← match first with
      | .ok reply => replyJson reply
      | .error message => pure (errorJson message)
    return Json.mkObj [("bytes", octets bytes),
      ("replies", toJson [first, ← replyJson (.bulk value)]), ("value", octets value)]
  return Json.mkObj [("cases", toJson cases), ("store", toJson store), ("boundary", toJson boundary)]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
