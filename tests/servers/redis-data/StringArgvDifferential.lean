module

import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Silmaril.Servers.Redis.StringArgv.Defs
meta import Silmaril.Servers.Redis.StringArgv.Defs

open Lean (Json fromJson? toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Store Value)
open Silmaril.Servers.Redis.StringArgv

private def octets (bytes : List Nat) : Bytes := bytes.map UInt8.ofNat
private def jsonBytes (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .null => .ok .null
  | .bulk bytes => .ok (Json.mkObj [("bulk", jsonBytes bytes)])
  | .integer value => .ok (toJson value)
  | reply => .error s!"unexpected string handler reply {repr reply}"

private def handlerText : Silmaril.Servers.Redis.Data.Error → Except String String
  | .wrongType => .ok "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger => .ok "ERR value is not an integer or out of range"
  | .incrementOverflow => .ok "ERR increment or decrement would overflow"
  | .decrementOverflow => .ok "ERR decrement would overflow"
  | reason => .error s!"unexpected string handler error {repr reason}"

private def rejection : Error → String
  | .missingCommand => "missingCommand"
  | .unsupportedCommand => "unsupportedCommand"
  | .wrongArity name => s!"wrongArity:{(String.fromUTF8! ⟨name.token.toArray⟩).toLower}"
  | .plainSet => "plainSet"
  | .setOptions => "setOptions"
  | .getexOptions => "getexOptions"

private def observation : Event → Except String (String × Json)
  | .executed _ (.ok reply) => do return ("executed", ← replyJson reply)
  | .executed _ (.error reason) => do
    return ("handlerError", Json.mkObj [("error", .str (← handlerText reason))])
  | .rejected reason => .ok (rejection reason, .null)

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) => Json.mkObj [("hash", toJson (hash.entries.map fun (field, value) =>
      [jsonBytes field, jsonBytes value]))]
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
  wires : List (List Nat)
  keys : List (List Nat)
  strings : List (List Nat × List Nat)
  listKey : List Nat
  listElement : List Nat
  deriving Lean.FromJson

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected fixture path")
  let .ok (input : Input) := (Json.parse (← IO.FS.readFile path)).bind fromJson?
    | throw (IO.userError "invalid string argv fixture")
  let initial := input.strings.foldl (fun store (key, value) => store.setString (octets key) (octets value))
    (Store.empty.write (octets input.listKey) (some (.list (octets input.listElement) [])))
  let suffix := "PING\r\n".toUTF8.data.toList
  for (wire, index) in input.wires.zipIdx do
    let (.ok (event, rest), next) := driveFrame initial (octets wire ++ suffix)
      | throw (IO.userError s!"framing failed in fixture {index}")
    unless rest == suffix do
      throw (IO.userError s!"suffix changed in fixture {index}")
    let .ok (kind, reply) := observation event
      | throw (IO.userError s!"unexpected event in fixture {index}: {repr event}")
    IO.println (Json.mkObj [
      ("kind", .str kind), ("reply", reply),
      ("store", toJson (input.keys.map fun key => jsonValue (next (octets key))))
    ]).compress
