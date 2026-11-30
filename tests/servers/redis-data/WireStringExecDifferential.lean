module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Strings.Checks
meta import Silmaril.Servers.Redis.WireExec.Strings.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec (FrameReply)
open Silmaril.Servers.Redis.WireExec.Strings (probeFrames probeOutcomes)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (Json.mkObj [("bulk", octets bytes)])
  | .array replies => do return toJson (← replies.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType => .ok (Json.mkObj [("error",
      .str "WRONGTYPE Operation against a key holding the wrong kind of value")])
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
  | some (.hash hash) => .ok (Json.mkObj [("hash",
      toJson (hash.entries.map fun (field, value) => [octets field, octets value]))])
  | some (.memberSet set) => .ok (Json.mkObj [("set", toJson (set.members.map octets))])
  | some _ => .error "unexpected fixture value type"

private def outcomesJson (after : Bool) : Except String (List Json) :=
  (probeOutcomes after).mapM fun (replies, store) => do
    let replies ← replies.mapM frameJson
    let store ← store.mapM fun (key, value) => do return [octets key, ← valueJson value]
    return Json.mkObj [("replies", toJson replies), ("store", toJson store)]

public def main : IO Unit := do
  let .ok before := outcomesJson false | throw (IO.userError "could not encode observer before EXEC")
  let .ok after := outcomesJson true | throw (IO.userError "could not encode observer after EXEC")
  let frames := probeFrames.map fun (bytes, ids) =>
    Json.mkObj [("bytes", octets bytes), ("ids", toJson ids)]
  IO.println (Json.mkObj [("frames", toJson frames), ("before", toJson before),
    ("after", toJson after)]).compress
