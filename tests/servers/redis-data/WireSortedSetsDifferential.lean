module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.SortedSets.Checks
meta import Silmaril.Servers.Redis.WireExec.SortedSets.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec.SortedSets

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def replyJson : Reply → Except String Json
  | .null => .ok .null
  | .nullArray => .ok (Json.mkObj [("nullArray", .bool true)])
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | .array replies => do return toJson (← replies.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType =>
    .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .error error => .error s!"unexpected fixture error {repr error}"

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.memberSet value) => .ok (Json.mkObj [("set", toJson (value.members.map octets))])
  | some (.sortedSet value) =>
    .ok (Json.mkObj [("sortedSet", toJson (value.entries.map fun entry =>
      [bulk entry.member, Json.mkObj [("binary64", toJson entry.score.bits.toNat)]]))])
  | some _ => .error "unexpected fixture value type"

private def storeJson (rows : List (Bytes × Option Value)) : Except String Json := do
  return toJson (← rows.mapM fun (key, value) => do return [octets key, ← valueJson value])

private def frames (bytes : Bytes) (replies : List Json) : Json :=
  Json.mkObj [("bytes", octets bytes), ("replies", toJson replies)]

private def outcome (chooseB : Bool) : Except String Json := do
  let replies ← (probeOperations chooseB).mapM (fun (_, reply) => responseJson reply)
  return Json.mkObj [("replies", toJson replies), ("store", ← storeJson (probeStore chooseB))]

private def fixture : Except String Json := do
  let (multi, exec, observe) := probeControls
  let (before, after) := probeObservers
  let calls := probeOperations false
  let requests := calls.flatMap Prod.fst
  let boundary ← probeBoundaries.mapM fun (bytes, first) => do
    let observed ← match first with
      | .error message => .ok (errorJson message)
      | .ok reply => replyJson reply
    return frames bytes [observed, ← responseJson before]
  return Json.mkObj [
    ("plain", octets requests),
    ("queue", frames (multi ++ requests) (.str "OK" :: calls.map (fun _ => .str "QUEUED"))),
    ("exec", octets exec),
    ("before", frames observe [← responseJson before]),
    ("after", frames observe [← responseJson after]),
    ("initial", ← storeJson probeInitial),
    ("outcomes", toJson [← outcome false, ← outcome true]),
    ("boundary", toJson boundary),
    ("rejected_exec", frames probeRejectedExec
      [.str "OK", .str "QUEUED", toJson [← replyJson .nullArray], ← responseJson before])]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
