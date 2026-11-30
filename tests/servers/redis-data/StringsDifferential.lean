module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Strings.Defs
meta import Silmaril.Servers.Redis.Data.Strings.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def conditionArgs : Strings.SetCondition → List Bytes
  | .nx => [bytes "NX"]
  | .xx => [bytes "XX"]
  | .ifeq expected => [bytes "IFEQ", expected]
  | .ifne expected => [bytes "IFNE", expected]

private def optionArgs : Strings.SetOptions → List Bytes
  | .condition test => conditionArgs test
  | .get test => test.elim [] conditionArgs ++ [bytes "GET"]

private def stringsArgs : Strings.Command → List Bytes
  | .getdel k => [bytes "GETDEL", k]
  | .setnx k v => [bytes "SETNX", k, v]
  | .msetnx k v ps => bytes "MSETNX" :: k :: v :: ps.flatMap fun (k, v) => [k, v]
  | .getset k v => [bytes "GETSET", k, v]
  | .getex k => [bytes "GETEX", k]
  | .substr k start stop => [bytes "SUBSTR", k, start, stop]
  | .set k v opts => [bytes "SET", k, v] ++ optionArgs opts
  | .incr k => [bytes "INCR", k]
  | .decr k => [bytes "DECR", k]
  | .incrby k delta => [bytes "INCRBY", k, delta]
  | .decrby k delta => [bytes "DECRBY", k, delta]

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .status text => .str text
  | .score value => Json.mkObj [("binary64", toJson value.bits.toNat)]

private def jsonError : Error → String
  | .incrementOverflow => "ERR increment or decrement would overflow"
  | .decrementOverflow => "ERR decrement would overflow"
  | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger => "ERR value is not an integer or out of range"
  | reason => s!"unexpected string fixture error: {repr reason}"

private def jsonResponse : Response → Json
  | .ok reply => jsonReply reply
  | .error reason => Json.mkObj [("error", .str (jsonError reason))]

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

private inductive Request where
  | string (command : Strings.Command)
  | seedString (key : Key) (value : Bytes)
  | seedList (key : Key) (value : Bytes)
  | clear (key : Key)

private def argv : Request → List Bytes
  | .string command => stringsArgs command
  | .seedString k v => [bytes "SET", k, v]
  | .seedList k v => [bytes "LPUSH", k, v]
  | .clear k => [bytes "DEL", k]

private def run (store : Store) : Request → Response × Store
  | .string command => Strings.step store command
  | .seedString k v => step Limits.default store (.set k v)
  | .seedList k v => step Limits.default store (.lpush k v [])
  | .clear k => step Limits.default store (.del k [])

private def k : Key := [0, 255]
private def l : Key := []
private def other : Key := [97]
private def binary : Bytes := [0, 255, 13, 10]
private def minText : Bytes := bytes "-9223372036854775808"
private def maxText : Bytes := bytes "9223372036854775807"
private def zero : Bytes := bytes "0"
private def one : Bytes := bytes "1"
private def minusOne : Bytes := bytes "-1"

private def retrievalCases : List Request :=
  [.string (.getdel k), .string (.getex k), .string (.getset k []),
   .string (.getex k), .string (.getdel k), .string (.getset k binary),
   .string (.getset k one), .string (.getex k), .string (.getdel k),
   .seedList l binary, .string (.getdel l), .string (.getex l), .string (.getset l []),
   .string (.substr k zero minusOne), .seedString k binary,
   .string (.substr k (bytes "-3") (bytes "-2")), .string (.substr k zero (bytes "-100")),
   .string (.substr k (bytes "-99") (bytes "-100")), .string (.substr k minText maxText),
   .string (.substr k maxText maxText), .string (.substr l zero minusOne),
   .string (.substr l (bytes "01") minusOne), .string (.substr l zero (bytes "9223372036854775808")),
   .seedString k [], .string (.substr k zero minusOne), .clear k, .clear l]

private def conditionalCases : List Request :=
  [.string (.setnx k []), .string (.setnx k binary),
   .seedList l binary, .string (.setnx l []),
   .string (.msetnx other one [(l, [])]), .string (.msetnx other [] [(k, binary)]),
   .clear k, .clear l, .string (.msetnx k binary [(other, binary), (k, [])]),
   .string (.msetnx k one [(k, binary)]), .clear k, .clear other] ++
  setCases ++
  [.seedString k one, .string (.set k binary (.condition (.ifeq (bytes "01")))),
   .string (.set k binary (.condition (.ifeq one))), .clear k]
where
  setCases : List Request :=
    let conditions := [.nx, .xx, .ifeq binary, .ifne binary]
    let options := [.get none] ++ conditions.map .condition ++ conditions.map (.get ∘ some)
    options.flatMap fun opts =>
      let request := Request.string (.set k [42] opts)
      [request, .seedString k binary, request, .seedString k [], request,
       .clear k, .seedList k binary, request, .clear k]

private def arithmeticCases : List Request :=
  [.string (.incr k), .string (.decr l), .string (.decr k),
   .string (.incrby k minText), .string (.decr k), .string (.decrby k one),
   .string (.incrby k maxText), .string (.decrby k minusOne),
   .string (.decrby other zero), .clear other, .string (.decrby other minText),
   .seedString k maxText, .string (.incr k), .string (.incrby k one),
   .string (.decrby k minusOne), .string (.incrby k minText),
   .string (.decrby k maxText), .string (.decrby k minText),
   .clear k, .seedString k one, .string (.decrby k minText),
   .clear l, .seedList l binary, .string (.incr l), .string (.decr l),
   .string (.incrby l one), .string (.decrby l zero), .string (.decrby l minText)] ++
  malformed.flatMap (fun value =>
    [.seedString k value, .string (.incr k), .string (.decr k), .string (.incrby k one),
     .string (.decrby k one), .string (.incrby l value), .string (.decrby l value)])
where
  malformed : List Bytes := [[], [0x31, 0], [255]] ++
    ["+1", "01", "-0", "-01", " 1", "1 ", "1.0", "9223372036854775808",
      "-9223372036854775809", "999999999999999999999"].map bytes

public def main : IO Unit := do
  let mut store := Store.empty
  for request in retrievalCases ++ conditionalCases ++ arithmeticCases do
    let (reply, next) := run store request
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson ((argv request).map jsonBytes)),
      ("reply", jsonResponse reply),
      ("store", toJson ([k, l, other].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
