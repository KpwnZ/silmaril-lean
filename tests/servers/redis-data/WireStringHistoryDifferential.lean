module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireHistory.Strings.Checks
meta import Silmaril.Servers.Redis.WireHistory.Strings.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireHistory.Strings (probePipelines probeOutcomes rejectedPipeline)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (Json.mkObj [("bulk", octets bytes)])
  | .array replies => do return toJson (← replies.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType => .ok (Json.mkObj [("error",
      .str "WRONGTYPE Operation against a key holding the wrong kind of value")])
  | .error error => .error s!"unexpected fixture error {repr error}"

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some (.hash h) => .ok (Json.mkObj [("hash",
      toJson (h.entries.map fun (field, value) => [octets field, octets value]))])
  | some (.memberSet s) => .ok (Json.mkObj [("set", toJson (s.members.map octets))])
  | some _ => .error "unexpected fixture value type"

public def main : IO Unit := do
  let encoded := probeOutcomes.mapM fun (replies, store) => do
    let replies ← replies.mapM responseJson
    let store ← store.mapM fun (key, value) => do return [octets key, ← valueJson value]
    return Json.mkObj [("replies", toJson replies), ("store", toJson store)]
  let .ok outcomes := encoded | throw (IO.userError "could not encode checked observations")
  let pipelines := probePipelines.map fun (bytes, ids) =>
    Json.mkObj [("bytes", octets bytes), ("ids", toJson ids)]
  IO.println (Json.mkObj [("pipelines", toJson pipelines), ("outcomes", toJson outcomes),
    ("rejectedPipeline", octets rejectedPipeline)]).compress
