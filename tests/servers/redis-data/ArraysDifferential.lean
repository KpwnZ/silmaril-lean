module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Arrays.Defs
import Silmaril.Servers.Redis.Data.Sets.Defs
import Silmaril.Servers.Redis.Data.SortedSets.Defs
meta import Silmaril.Servers.Redis.Data.Arrays.Defs
meta import Silmaril.Servers.Redis.Data.Sets.Defs
meta import Silmaril.Servers.Redis.Data.SortedSets.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def number (value : Int) : Bytes := bytes (toString value)

private def argv : Arrays.Command → List Bytes
  | .arset k i v vs => bytes "ARSET" :: k :: number i :: v :: vs
  | .armset k i v ps => bytes "ARMSET" :: k :: number i :: v ::
      ps.flatMap (fun (j, w) => [number j, w])
  | .arget k i => [bytes "ARGET", k, number i]
  | .armget k i is => bytes "ARMGET" :: k :: number i :: is.map number
  | .argetrange k i j => [bytes "ARGETRANGE", k, number i, number j]
  | .ardel k i is => bytes "ARDEL" :: k :: number i :: is.map number
  | .ardelrange k i j rs => bytes "ARDELRANGE" :: k :: number i :: number j ::
      rs.flatMap (fun (lo, hi) => [number lo, number hi])
  | .arlen k => [bytes "ARLEN", k]
  | .arcount k => [bytes "ARCOUNT", k]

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

private def wrongType : String := "WRONGTYPE Operation against a key holding the wrong kind of value"

private def arrayError : Arrays.Error → String
  | .wrongType => wrongType
  | .invalidIndex => "ERR invalid array index"
  | .indexOverflow => "ERR array index overflow"
  | .rangeTooLarge => "ERR range exceeds maximum of 1000000 items"

private def dataError (reason : Error) : String :=
  if reason = .wrongType then wrongType else s!"unexpected foundation error: {repr reason}"

private def jsonResponse {E : Type} (error : E → String) : Except E Reply → Json
  | .ok reply => jsonReply reply
  | .error reason => Json.mkObj [("error", .str (error reason))]

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) => Json.mkObj [("hash", toJson (hash.entries.map fun (field, value) =>
      [jsonBytes field, jsonBytes value]))]
  | some (.array value) => Json.mkObj [("array", toJson (value.entries.map fun (index, slot) =>
      [toJson index, jsonBytes slot]))]
  | some (.memberSet set) => Json.mkObj [("set", toJson (set.members.map jsonBytes))]
  | some (.sortedSet zset) => Json.mkObj [("sortedSet", toJson (zset.entries.map fun entry =>
      [Json.mkObj [("bulk", jsonBytes entry.member)],
       Json.mkObj [("binary64", toJson entry.score.bits.toNat)]]))]
  | some (.stream stream) => Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (jsonBytes field, jsonBytes value)))),
      ("lastGenerated", .str stream.lastGenerated.token)]

private structure FixtureStep where
  args : List Bytes
  run : Store → Json × Store

private def arraySteps (commands : List Arrays.Command) : List FixtureStep :=
  commands.map fun command => ⟨argv command, fun store =>
    let (reply, next) := Arrays.step store command
    (jsonResponse arrayError reply, next)⟩

private def dataStep (command : Command) (args : List Bytes) : FixtureStep :=
  ⟨args, fun store =>
    let (reply, next) := step Limits.default store command
    (jsonResponse dataError reply, next)⟩

private def a : Key := [0, 255]
private def far : Key := bytes "far"
private def str : Key := bytes "str"
private def lst : Key := []
private def setKey : Key := bytes "set"
private def sortedSetKey : Key := bytes "zset"
private def payload : Bytes := [0, 255, 13, 10]
private def maxIndex : Int := 18446744073709551614
private def signedMax : Int := 9223372036854775807

private def seedSet : FixtureStep :=
  ⟨[bytes "SADD", setKey, [], payload], fun store =>
    match Sets.stepWith store (.sadd setKey [] [payload]) [] with
    | some (reply, next) => (jsonResponse dataError reply, next)
    | none => (.str "inadmissible set setup", store)⟩

private def seedSortedSet : FixtureStep :=
  ⟨[bytes "ZADD", sortedSetKey, bytes "1", payload, bytes "0", []], fun store =>
    let (reply, next) := SortedSets.step store
      (.zadd sortedSetKey {} (0x3ff0000000000000, payload) [(0, [])])
    (jsonResponse dataError reply, next)⟩

private def fixture : List FixtureStep :=
  arraySteps [
    .arlen a, .arcount a, .arget a 0, .armget a 2 [2, 0], .argetrange a 5 3,
    .ardel a 2 [2, 0], .ardelrange a maxIndex 0 [], .arget a (-1),
    .arset a 3 [] [payload, bytes "-0.0", bytes "12345"], .arlen a, .arcount a,
    .arset a 2 [42] [[7]], .armset a 4097 (bytes "01") [(4, []), (4097, bytes "1.0")],
    .armget a 4097 [0, 4, 5, 6, 4097], .argetrange a 1 7, .argetrange a 7 1,
    .argetrange a 0 1000000, .argetrange a 1000000 0, .argetrange a maxIndex (maxIndex - 1),
    .armget a 4 [(maxIndex + 1)], .armset a 0 [1] [(maxIndex + 2, [2])],
    .ardel a 3 [-1], .ardelrange a 0 4097 [(0, -1)],
    .ardel a 4097 [4097, 100], .arlen a, .arcount a,
    .ardelrange a 5 3 [(4, 5), (7, 6)], .arlen a, .ardel a 2 [2], .arlen a,
    .arset far (signedMax - 1) [7] [], .arlen far,
    .arset far (-9223372036854775809) [8] [], .arlen far,
    .arget far signedMax, .arget far (-9223372036854775808),
    .arset far (-18446744073709551615) [9] [], .arget far 1,
    .arget far (-18446744073709551616), .arget far (-18446744073709551617),
    .arset far (maxIndex - 1) [10] [[11]], .arlen far, .arget far maxIndex,
    .arset far maxIndex [12] [[13]], .arset far (maxIndex + 1) [14] [],
    .ardel far maxIndex [], .arlen far,
    .ardelrange far maxIndex 0 [(0, maxIndex)], .arcount far, .arlen far,
    .arset a 100 [] []] ++
  [dataStep (.set str payload) [bytes "SET", str, payload],
   dataStep (.lpush lst payload []) [bytes "LPUSH", lst, payload],
   dataStep (.get a) [bytes "GET", a],
   dataStep (.lpop a) [bytes "LPOP", a],
   dataStep (.mget a [str, lst]) [bytes "MGET", a, str, lst]] ++
  arraySteps [
    .arget str (-1), .armget str 0 [-1], .argetrange str 0 (-1), .argetrange str 0 1000000,
    .arset str (-1) [] [], .arset str maxIndex [] [[]], .arset lst 0 [] [],
    .armset str 0 [] [(-1, [])], .armset str 0 [] [],
    .ardel str 0 [-1], .ardel lst 0 [], .ardelrange str 0 0 [(0, -1)],
    .ardelrange lst 0 0 [], .arcount str, .arlen lst] ++
  [dataStep (.del a [a]) [bytes "DEL", a, a]] ++
  arraySteps [.arget a 100, .arset a 2 [] []] ++
  [dataStep (.set a []) [bytes "SET", a, []]] ++
  arraySteps [.arlen a] ++ [seedSet, seedSortedSet] ++
  arraySteps [.arget setKey 0, .arset setKey 3 [] [],
    .armget sortedSetKey 0 [7], .ardelrange sortedSetKey 0 8 []]

public def main : IO Unit := do
  let mut store := Store.empty
  for item in fixture do
    let (reply, next) := item.run store
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (item.args.map jsonBytes)),
      ("reply", reply),
      ("store", toJson ([a, far, str, lst, setKey, sortedSetKey].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
