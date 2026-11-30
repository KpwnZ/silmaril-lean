module

import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Silmaril.Servers.Redis.SetArgv.Defs
meta import Silmaril.Servers.Redis.SetArgv.Defs

open Lean (Json fromJson? toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.ListArgv (ascii)
open Silmaril.Servers.Redis.Data (Reply Store Value)
open Silmaril.Servers.Redis.SetArgv

private def octets (bytes : List Nat) : Bytes := bytes.map UInt8.ofNat
private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .status text => .str text
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)
  | .score value => Json.mkObj [("binary64", toJson value.bits.toNat)]

private def jsonError (text : String) : Json := Json.mkObj [("error", .str text)]

private def integerText : IntegerField → String
  | .numKeys => "ERR numkeys should be greater than 0"
  | .limit => "ERR LIMIT can't be negative"
  | .randomCount => "ERR value is not an integer or out of range"
  | .popCount => "ERR value is out of range, must be positive"

private def rejectionText : Error → String
  | .missingCommand => "missing command"
  | .unsupportedCommand => "unsupported command"
  | .wrongArity name =>
    let word := String.fromUTF8! ⟨name.token.toArray⟩
    s!"ERR wrong number of arguments for '{word.toLower}' command"
  | .syntax => "ERR syntax error"
  | .invalidInteger field => integerText field
  | .outOfRange .randomCount =>
    "ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807"
  | .outOfRange field => integerText field
  | .tooFewKeys => "ERR Number of keys can't be greater than number of args"

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.memberSet set) => Json.mkObj [("set", toJson (set.members.map jsonBytes))]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) => Json.mkObj [("hash", toJson (hash.entries.map fun (field, value) =>
      [jsonBytes field, jsonBytes value]))]
  | some (.sortedSet zset) => Json.mkObj [("sortedSet", toJson (zset.entries.map fun entry =>
      [Json.mkObj [("bulk", jsonBytes entry.member)],
       Json.mkObj [("binary64", toJson entry.score.bits.toNat)]]))]
  | some (.array array) => Json.mkObj [("array", toJson (array.entries.map fun (index, slot) =>
      [toJson index, jsonBytes slot]))]
  | some (.stream stream) => Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (jsonBytes field, jsonBytes value)))),
      ("lastGenerated", .str stream.lastGenerated.token)]

private structure Sample where
  wire : List Nat
  choice : List (List Nat)
  deriving Lean.FromJson

private structure Input where
  samples : List Sample
  keys : List (List Nat)
  deriving Lean.FromJson

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected fixture path")
  let .ok (input : Input) := (Json.parse (← IO.FS.readFile path)).bind fromJson?
    | throw (IO.userError "invalid set argv fixture")
  let suffix := ascii "PING\r\n"
  let mut store := Store.empty.setString (ascii "wrongtype") [0, 255]
  for (sample, index) in input.samples.zipIdx do
    let some (.ok (event, rest), next) :=
      driveFrameWith store (octets sample.wire ++ suffix) (sample.choice.map octets)
      | throw (IO.userError s!"framing failed or inadmissible choice in fixture {index}")
    unless rest == suffix do
      throw (IO.userError s!"suffix changed in fixture {index}")
    let (kind, reply) ← match event with
      | .executed _ (.ok reply) => pure ("executed", jsonReply reply)
      | .executed _ (.error .wrongType) =>
        pure ("handler error",
          jsonError "WRONGTYPE Operation against a key holding the wrong kind of value")
      | .executed _ (.error reason) => throw (IO.userError s!"unexpected handler error {repr reason}")
      | .rejected reason => pure ("rejected", jsonError (rejectionText reason))
    store := next
    IO.println (Json.mkObj [
      ("kind", .str kind),
      ("reply", reply),
      ("store", toJson (input.keys.map fun key =>
        Json.mkObj [("key", toJson key), ("value", jsonValue (store (octets key)))]))
    ]).compress
