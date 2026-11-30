module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Bitmaps.Checks
meta import Silmaril.Servers.Redis.WireExec.Bitmaps.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec (FrameReply)
open Silmaril.Servers.Redis.WireExec.Bitmaps (probeFrames probeStore probeBoundaries probeRejectedExec)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]

private def replyJson : Reply → Except String Json
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType => .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .error .offsetOutOfRange => .ok (errorJson "ERR bit offset is not an integer or out of range")
  | .error .invalidBitValue => .ok (errorJson "ERR bit is not an integer or out of range")
  | .error error => .error s!"unexpected fixture error {repr error}"

private def frameJson : FrameReply → Except String Json
  | .multiOK => .ok (.str "OK")
  | .queued => .ok (.str "QUEUED")
  | .command reply => responseJson reply
  | .exec replies => do return toJson (← replies.mapM responseJson)

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some _ => .error "unexpected fixture final value type"

private def frames (bytes : Bytes) (replies : List Json) : Json :=
  Json.mkObj [("bytes", octets bytes), ("replies", toJson replies)]

private def caseJson (item : Bytes × List FrameReply) : Except String Json := do
  return frames item.1 (← item.2.mapM frameJson)

private def fixture : Except String Json := do
  let (plain, queue, exec, before, after) := probeFrames
  let store ← probeStore.mapM fun (key, value) => do return [octets key, ← valueJson value]
  let boundary ← probeBoundaries.mapM fun (bytes, first) => do
    let reply ← match first with
      | .ok value => replyJson value
      | .error message => pure (errorJson message)
    return frames bytes [reply, bulk [0x80, 1]]
  let rejectedExec := frames probeRejectedExec
    [.str "OK", .str "QUEUED", toJson [errorJson "ERR syntax error"], bulk [0x80, 1]]
  return Json.mkObj [
    ("plain", ← caseJson plain), ("queue", ← caseJson queue), ("exec", ← caseJson exec),
    ("before", ← caseJson before), ("after", ← caseJson after), ("store", toJson store),
    ("boundary", toJson boundary), ("rejected_exec", rejectedExec)]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
