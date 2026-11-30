module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Stream.Defs
import Silmaril.Servers.Redis.Data.Arrays.Defs
meta import Silmaril.Servers.Redis.Data.Stream.Defs
meta import Silmaril.Servers.Redis.Data.Arrays.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def boundToken : Stream.Bound → String
  | .minimum => "-"
  | .maximum => "+"
  | .id value exclusive => (if exclusive then "(" else "") ++ value.token
  | .milliseconds ms exclusive => (if exclusive then "(" else "") ++ toString ms

private def countArgs : Option Int → List Bytes
  | none => []
  | some count => [bytes "COUNT", bytes (toString count)]

private def argv : Stream.Command → List Bytes
  | .xadd key entry noMkstream =>
    [bytes "XADD", key] ++ (if noMkstream then [bytes "NOMKSTREAM"] else []) ++
      [bytes entry.id.token] ++ entry.fields.flatMap fun (field, value) => [field, value]
  | .xlen key => [bytes "XLEN", key]
  | .xrange key start stop count =>
    [bytes "XRANGE", key, bytes (boundToken start), bytes (boundToken stop)] ++ countArgs count
  | .xrevrange key stop start count =>
    [bytes "XREVRANGE", key, bytes (boundToken stop), bytes (boundToken start)] ++ countArgs count
  | .xdel key id more => bytes "XDEL" :: key :: (id :: more).map (bytes ∘ Stream.ID.token)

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
  | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger => "ERR value is not an integer or out of range"
  | .streamZeroID => "ERR The ID specified in XADD must be greater than 0-0"
  | .streamIDExhausted => "ERR The stream has exhausted the last possible ID, unable to add more items"
  | .streamIDNotIncreasing => "ERR The ID specified in XADD is equal or smaller than the target stream top item"
  | .streamInvalidStart => "ERR invalid start ID for the interval"
  | .streamInvalidEnd => "ERR invalid end ID for the interval"
  | _ => "unexpected error in the streams differential"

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

private structure Sample where
  args : List Bytes
  step : Store → Json × Store

private def dataSample (args : List Bytes) (handle : Store → Response × Store) : Sample :=
  ⟨args, fun store =>
    let (reply, next) := handle store
    (jsonResponse reply, next)⟩

private def stream (command : Stream.Command) : Sample :=
  dataSample (argv command) (Stream.step · command)

private def legacy (args : List Bytes) (command : Command) : Sample :=
  dataSample args (step Limits.default · command)

private def array (args : List Bytes) (command : Arrays.Command) : Sample :=
  ⟨args, fun store =>
    let (reply, next) := Arrays.step store command
    let encoded := match reply with
      | .ok value => jsonReply value
      | .error .wrongType => jsonResponse (.error .wrongType)
      | .error reason => .str s!"unexpected array fixture error: {repr reason}"
    (encoded, next)⟩

private def key : Key := [0, 255]
private def other : Key := []
private def first : Stream.Entry := ⟨⟨0, 1⟩, ([], [0]), [([], [255]), ([13], [])]⟩
private def second : Stream.Entry := ⟨⟨0, Stream.ID.maxComponent⟩, ([1], [2]), []⟩
private def third : Stream.Entry := ⟨⟨1, 0⟩, (bytes "field", bytes "value"), []⟩
private def fourth : Stream.Entry := { third with id := ⟨1, 7⟩ }
private def largest : Stream.Entry := { third with id := .max }

private def samples : List Sample := [
  stream (.xlen key), stream (.xdel key first.id []),
  stream (.xrange key .minimum .maximum), stream (.xrange key .minimum .maximum (some 0)),
  stream (.xrevrange key .maximum .minimum (some (-1))),
  stream (.xadd key first true), stream (.xadd key { first with id := .min } true),
  legacy [bytes "SET", other, bytes "str"] (.set other (bytes "str")),
  stream (.xadd other first true), stream (.xadd other { first with id := .min }),
  stream (.xlen other), stream (.xdel other first.id []),
  stream (.xrange other .minimum .maximum (some 0)),
  stream (.xrange other .minimum .maximum (some (2 ^ 63))),
  stream (.xrevrange other .maximum .minimum (some (-(2 ^ 63) - 1))),
  stream (.xrange other (.id .max true) .maximum (some (2 ^ 63))),
  stream (.xrevrange other (.id .min true) .minimum),
  stream (.xadd key first), stream (.xadd key second true),
  dataSample [bytes "XADD", key, bytes "1", bytes "field", bytes "value"]
    (Stream.step · (.xadd key third)),
  stream (.xadd key fourth), stream (.xadd key fourth), stream (.xadd key second),
  stream (.xlen key), stream (.xrange key .minimum .maximum),
  stream (.xrange key .minimum .maximum (some 1)), stream (.xrange key .minimum .maximum (some 0)),
  stream (.xrange key .minimum .maximum (some (-(2 ^ 63)))),
  stream (.xrange key (.milliseconds 0) (.milliseconds 0)),
  stream (.xrange key (.milliseconds 1 true) (.milliseconds 1)),
  stream (.xrange key (.id first.id true) (.id third.id true)),
  stream (.xrange key .maximum .minimum),
  stream (.xrevrange key .maximum .minimum (some 2)),
  stream (.xrevrange key (.milliseconds 1) (.milliseconds 1)),
  stream (.xrevrange key (.milliseconds 0 true) .minimum),
  legacy [bytes "GET", key] (.get key), legacy [bytes "MGET", key, other] (.mget key [other]),
  legacy [bytes "LPUSH", key, bytes "v"] (.lpush key (bytes "v") []),
  stream (.xdel key fourth.id [fourth.id, .min]),
  dataSample [bytes "XDEL", key, bytes "1"] (Stream.step · (.xdel key third.id [])),
  stream (.xadd key fourth), stream (.xdel key first.id [second.id, first.id]),
  stream (.xlen key), stream (.xrange key .minimum .maximum),
  stream (.xrevrange key .maximum .minimum (some 0)), stream (.xadd key fourth true),
  stream (.xadd key largest true), stream (.xrange key (.id .max) .maximum (some (2 ^ 63 - 1))),
  stream (.xrange key (.milliseconds Stream.ID.maxComponent) (.milliseconds Stream.ID.maxComponent)),
  stream (.xrevrange key .maximum (.id .max true)), stream (.xdel key largest.id [largest.id]),
  stream (.xadd key first), stream (.xadd key { first with id := .min }),
  legacy [bytes "DEL", key, key] (.del key [key]), stream (.xadd key first),
  legacy [bytes "SET", key, bytes "str"] (.set key (bytes "str")), stream (.xlen key),
  legacy [bytes "DEL", other] (.del other []),
  array [bytes "ARMSET", other, bytes "2", [], bytes "4", [255]]
    (.armset other 2 [] [(4, [255])]),
  stream (.xadd other first true), stream (.xlen other),
  stream (.xrange other .minimum .maximum (some 0)),
  stream (.xrevrange other .maximum .minimum), stream (.xdel other first.id []),
  legacy [bytes "DEL", key] (.del key []), stream (.xadd key first),
  stream (.xdel key first.id []),
  array [bytes "ARGET", key, bytes "0"] (.arget key 0),
  array [bytes "ARSET", key, bytes "0", []] (.arset key 0 [] [])]

public def main : IO Unit := do
  let mut store := Store.empty
  for sample in samples do
    let (reply, next) := sample.step store
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (sample.args.map jsonBytes)),
      ("reply", reply),
      ("store", toJson ([key, other].map fun k =>
        Json.mkObj [("key", jsonBytes k), ("value", jsonValue (store k))]))
    ]).compress
