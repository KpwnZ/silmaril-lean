module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Hash.Defs
import Silmaril.Servers.Redis.Data.HyperLogLog.Defs
meta import Silmaril.Servers.Redis.Data.Hash.Defs
meta import Silmaril.Servers.Redis.Data.HyperLogLog.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.HyperLogLog (Request)

private abbrev FixtureRequest := Sum Request Hash.Command

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def k : Key := [0, 255]
private def l : Key := [76]

private def data (argv : List Bytes) (command : Command) : List Bytes × FixtureRequest :=
  (argv, .inl (.inl command))

private def add (elements : List Bytes) : List Bytes × FixtureRequest :=
  (bytes "PFADD" :: k :: elements, .inl (.inr (.pfadd k elements)))

private def set (value : Bytes) : List Bytes × FixtureRequest :=
  data [bytes "SET", k, value] (.set k value)

private def get : List Bytes × FixtureRequest :=
  data [bytes "GET", k] (.get k)

private def del : List Bytes × FixtureRequest :=
  data [bytes "DEL", k] (.del k [])

private def hset : List Bytes × FixtureRequest :=
  ([bytes "HSET", k, [13], [0, 255]], .inr (.hset k ([13], [0, 255]) []))

private def header : Bytes := [72, 89, 76, 76, 1, 222, 0, 255, 17, 2, 3, 4, 5, 6, 7, 8]
private def rank51AtEnd : Bytes := [34, 149, 231, 118, 220, 21, 202, 63]
private def rank33AtStart : Bytes := [250, 212, 246, 241, 152, 125, 208, 250]
private def rank1AtOne : Bytes := [232, 90, 40, 96, 105, 80, 230, 18]
private def rank2AtThree : Bytes := [58, 123, 107, 234, 162, 231, 28, 27]

private def cases : List (List Bytes × FixtureRequest) :=
  [get, add [], add [], get, hset, add [[]], add [[]],
   add [[91, 108, 137, 134, 38, 45, 172, 76]], -- Lower rank at the empty input's index.
   add [[213, 34, 187, 136, 237, 189, 64, 76]], -- Higher rank at that index.
   add [[0, 255, 13, 10], List.range 8 |>.map UInt8.ofNat, List.range 17 |>.map UInt8.ofNat],
   get, set [0, 255, 13, 10], get, add [], add [[0, 255]],
   set ((header.set 0 0) ++ [127, 255]), add [[0]],
   set ((header.set 4 2) ++ [127, 255]), add [],
   set ((header.set 4 0) ++ [127, 255]), add [[0]],
   set (header ++ [127]), add [], get, del,
   data [bytes "LPUSH", k, [0]] (.lpush k [0] []), add [], add [[]], get,
   del, hset, add [], add [[]], get,
   data [bytes "SET", l, [255]] (.set l [255]),
   -- Noncanonical but complete opcodes, including a short XZERO and adjacent VALs.
   set (header ++ [64, 0, 0, 128, 128, 128, 128, 128, 128, 128, 127, 246]),
   add [rank1AtOne], add [rank2AtThree], get,
   set (header ++ [87, 49, 132, 104, 204]), add [[]],
   add [[213, 34, 187, 136, 237, 189, 64, 76]], get,
   add [rank51AtEnd, rank51AtEnd], get,
   set ((header.set 4 0) ++ List.replicate 12287 0 ++ [252]),
   add [rank51AtEnd], add [rank33AtStart], get,
   del, add [rank33AtStart, rank51AtEnd], del] ++
  (List.range 20).map (fun batch =>
    add ((List.range 128).map fun i => bytes (toString (128 * batch + i)) ++ [0, 255]))

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonResponse : Response → Json
  | .ok .ok => .str "OK"
  | .ok .null => .null
  | .ok (.bulk value) => Json.mkObj [("bulk", jsonBytes value)]
  | .ok (.integer value) => toJson value
  | .error .wrongType =>
    Json.mkObj [("error", .str "WRONGTYPE Operation against a key holding the wrong kind of value")]
  | .error .invalidHyperLogLogString =>
    Json.mkObj [("error", .str "WRONGTYPE Key is not a valid HyperLogLog string value.")]
  | reply => .str s!"unexpected fixture reply {repr reply}"

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) =>
    let entries := hash.entries.mergeSort (fun a b => compare a.1 b.1 != .gt)
    Json.mkObj [("hash", toJson (entries.map fun (field, value) => [jsonBytes field, jsonBytes value]))]
  | some (.memberSet value) => Json.mkObj [("set", toJson (value.members.map jsonBytes))]
  | some (.sortedSet zset) => Json.mkObj [("sortedSet", toJson (zset.entries.map fun entry =>
      [Json.mkObj [("bulk", jsonBytes entry.member)],
       Json.mkObj [("binary64", toJson entry.score.bits.toNat)]]))]
  | some (.array array) => Json.mkObj [("array", toJson (array.entries.map fun (index, slot) =>
      [toJson index, jsonBytes slot]))]
  | some (.stream stream) => Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (jsonBytes field, jsonBytes value)))),
      ("lastGenerated", .str stream.lastGenerated.token)]

private def step (sparseMaxBytes : Nat) (store : Store) :
    FixtureRequest → Option (Response × Store)
  | .inl request => HyperLogLog.step Limits.default sparseMaxBytes store request
  | .inr command =>
    match Hash.execute store command with
    | .ok (.exact reply, next) => some (.ok reply, next)
    | .error reason => some (.error reason, store)
    | .ok _ => none

public def main : IO Unit := do
  for sparseMaxBytes in [0, 20, 21, 3000] do
    let mut store := Store.empty
    for (argv, request) in cases do
      let some (reply, next) := step sparseMaxBytes store request
        | throw (IO.userError "fixture left the deterministic handler domain")
      store := next
      IO.println <| (Json.mkObj [
        ("sparseMaxBytes", toJson sparseMaxBytes),
        ("argv", toJson (argv.map jsonBytes)),
        ("reply", jsonResponse reply),
        ("store", toJson ([k, l].map fun key =>
          Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
      ]).compress
