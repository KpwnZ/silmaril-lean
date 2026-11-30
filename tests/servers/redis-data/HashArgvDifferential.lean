module

import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Silmaril.Servers.Redis.HashArgv.Defs
meta import Silmaril.Servers.Redis.HashArgv.Defs

open Lean (Json fromJson? toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.ListArgv (ascii)
open Silmaril.Servers.Redis.Data (Reply Store Value)
open Silmaril.Servers.Redis.Data.Hash (Field)
open Silmaril.Servers.Redis.HashArgv

private def octets (bytes : List Nat) : Bytes := bytes.map UInt8.ofNat
private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)
private def jsonFields (fields : List Field) : Json :=
  toJson (fields.map fun (field, value) => [jsonBytes field, jsonBytes value])

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .status text => .str text
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)
  | .score value => Json.mkObj [("binary64", toJson value.bits.toNat)]

private def jsonError (text : String) : Json :=
  Json.mkObj [("exact", Json.mkObj [("error", .str text)])]

private def jsonSpec (response : Response) : IO Json := do
  match response with
  | .error .wrongType => return jsonError "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .ok (.exact reply) => return Json.mkObj [("exact", jsonReply reply)]
  | .ok (.permutation fields projection) =>
    let view := match projection with
      | .fields => "fields"
      | .values => "values"
      | .pairs => "pairs"
    return Json.mkObj [("permutation", jsonFields fields), ("view", .str view)]
  | _ => throw (IO.userError s!"unexpected handler response {repr response}")

private def rejectionText : Error → IO String
  | .wrongArity name => return s!"ERR wrong number of arguments for '{name.spelling.toLower}' command"
  | .expectedFields .hgetdel => return "ERR Mandatory argument FIELDS is missing or not at the right position"
  | .expectedFields .hsetex => return "ERR missing FIELDS argument"
  | .invalidCount .hgetdel => return "ERR Number of fields must be a positive integer"
  | .invalidCount .hsetex => return "ERR invalid number of fields"
  | .countMismatch .hgetdel => return "ERR The `numfields` parameter must match the number of arguments"
  | .countMismatch .hsetex => return "ERR wrong number of arguments"
  | .duplicateFields => return "ERR FIELDS keyword specified multiple times"
  | .duplicateCondition => return "ERR Only one of FXX or FNX arguments can be specified"
  | .duplicateKeepTTL => return "ERR Only one of EX, PX, EXAT, PXAT or KEEPTTL arguments can be specified"
  | .unknownOption word => return s!"ERR unknown argument: {String.fromUTF8! ⟨word.toArray⟩}"
  | reason => throw (IO.userError s!"unexpected argv rejection {repr reason}")

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.hash hash) => Json.mkObj [("hash", jsonFields hash.entries)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.memberSet set) => Json.mkObj [("set", toJson (set.members.map jsonBytes))]
  | some (.sortedSet zset) => Json.mkObj [("sortedSet", toJson (zset.entries.map fun entry =>
      [Json.mkObj [("bulk", jsonBytes entry.member)],
       Json.mkObj [("binary64", toJson entry.score.bits.toNat)]]))]
  | some (.array array) => Json.mkObj [("array", toJson (array.entries.map fun (index, slot) =>
      [toJson index, jsonBytes slot]))]
  | some (.stream stream) => Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (jsonBytes field, jsonBytes value)))),
      ("lastGenerated", .str stream.lastGenerated.token)]

private structure Input where
  frames : List (List Nat)
  keys : List (List Nat)
  deriving Lean.FromJson

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected fixture path")
  let .ok (input : Input) := (Json.parse (← IO.FS.readFile path)).bind fromJson?
    | throw (IO.userError "invalid hash argv fixtures")
  let suffix : Bytes := [0, 255, 0x2a, 0x31]
  let mut store := Store.empty.setString (ascii "wrongtype") [0, 255]
  for (wire, id) in input.frames.zipIdx do
    let (result, next) := driveFrame store id (octets wire ++ suffix)
    let .ok (event, rest) := result | throw (IO.userError s!"framing failed in fixture {id}")
    unless rest == suffix do
      throw (IO.userError s!"suffix changed in fixture {id}")
    let (kind, reply) ← match event with
      | .executed op => do
        unless op.id == id do throw (IO.userError s!"operation id changed in fixture {id}")
        pure ("executed", ← jsonSpec op.resp)
      | .rejected reason => pure ("rejected", jsonError (← rejectionText reason))
    store := next
    IO.println (Json.mkObj [
      ("kind", .str kind),
      ("reply", reply),
      ("store", toJson (input.keys.map fun key =>
        Json.mkObj [("key", toJson key), ("value", jsonValue (store (octets key)))]))
    ]).compress
