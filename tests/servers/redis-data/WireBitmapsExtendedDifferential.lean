module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Checks
meta import Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec.Bitmaps.Extended

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def boundaryJson : Except String Reply → Except String Json
  | .ok reply => replyJson reply
  | .error message => .ok (errorJson message)

private def responseJson : Request → Response → Except String Json
  | _, .ok reply => replyJson reply
  | _, .error .wrongType =>
    .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .inr (.bitpos ..), .error .invalidBitValue =>
    .ok (errorJson "ERR The bit argument must be 1 or 0.")
  | _, .error error => .error s!"unexpected fixture error {repr error}"

private def observerJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error error => .error s!"unexpected observer error {repr error}"

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some _ => .error "unexpected fixture final value type"

private def frames (bytes : Bytes) (replies : List Json) : Json :=
  Json.mkObj [("bytes", octets bytes), ("replies", toJson replies)]

private def fixture : Except String Json := do
  let (multi, exec, observe) := probeControls
  let (before, after) := probeObservers
  let requests := probeOperations.flatMap Prod.fst
  let replies ← probeOperations.mapM fun (_, command, reply) => responseJson command reply
  let store ← probeStore.mapM fun (key, value) => do return [octets key, ← valueJson value]
  let boundary ← probeBoundaries.mapM fun (bytes, first) => do
    return frames bytes [← boundaryJson first, bulk [0x80, 1]]
  let (rejected, rejectedReply) := probeRejectedExec
  return Json.mkObj [
    ("plain", frames requests replies),
    ("queue", frames (multi ++ requests) (.str "OK" :: replies.map (fun _ => .str "QUEUED"))),
    ("exec", frames exec [toJson replies]),
    ("before", frames observe [← observerJson before]),
    ("after", frames observe [← observerJson after]),
    ("store", toJson store),
    ("boundary", toJson boundary),
    ("rejected_exec", frames rejected
      [.str "OK", .str "QUEUED", toJson [← boundaryJson rejectedReply], bulk [0x80, 1]])]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
