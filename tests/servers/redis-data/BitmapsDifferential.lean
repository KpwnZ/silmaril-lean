module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Bitmaps.Defs
meta import Silmaril.Servers.Redis.Data.Bitmaps.Defs
import Silmaril.Servers.Redis.Data.Hash.Defs
meta import Silmaril.Servers.Redis.Data.Hash.Defs

set_option autoImplicit false

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Error Limits Reply Response Store Value)
open Silmaril.Servers.Redis.Data.Bitmaps (Command Operation PosRange Range RangeUnit)

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def number (value : Int) : Bytes := bytes (toString value)

private def Operation.token : Operation → String
  | .and => "AND"
  | .or => "OR"
  | .xor => "XOR"
  | .not => "NOT"
  | .diff => "DIFF"
  | .diff1 => "DIFF1"
  | .andor => "ANDOR"
  | .one => "ONE"

private def bounds (range : Range) (explicitByte : Bool) : List Bytes :=
  [number range.start, number range.stop] ++ match range.unit with
  | .byte => if explicitByte then [bytes "BYTE"] else []
  | .bit => [bytes "BIT"]

private def argv : Command → List Bytes
  | .getbit k offset => [bytes "GETBIT", k, number offset]
  | .setbit k offset value => [bytes "SETBIT", k, number offset, number value]
  | .bitcount k none => [bytes "BITCOUNT", k]
  | .bitcount k (some range) => [bytes "BITCOUNT", k] ++ bounds range true
  | .bitpos k value range => [bytes "BITPOS", k, number value] ++ match range with
    | .whole => []
    | .from start => [number start]
    | .bounded range => bounds range false
  | .bitop op dest first more => bytes "BITOP" :: bytes (Operation.token op) :: dest :: first :: more

private def errorText (command : Command) (reason : Error) : String :=
  match reason, command with
  | .wrongType, _ => "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger, _ => "ERR value is not an integer or out of range"
  | .offsetOutOfRange, _ => "ERR bit offset is not an integer or out of range"
  | .invalidBitValue, .setbit .. => "ERR bit is not an integer or out of range"
  | .invalidBitValue, .bitpos .. => "ERR The bit argument must be 1 or 0."
  | .invalidBitOpSourceCount, .bitop .not .. =>
    "ERR BITOP NOT must be called with a single source key."
  | .invalidBitOpSourceCount, .bitop op .. =>
    "ERR BITOP " ++ Operation.token op ++ " must be called with at least two source keys."
  | _, _ => "unexpected bitmap error"

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .integer value => toJson value
  | _ => .str "unexpected bitmap reply"

private def jsonResponse (formatError : Error → String) : Response → Json
  | .ok reply => jsonReply reply
  | .error reason => Json.mkObj [("error", .str (formatError reason))]

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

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

private def k : Key := [0, 255]
private def l : Key := []
private def dest : Key := [100]
private def missing : Key := [109]
private def keys : List Key := [k, l, dest, missing]
private def minInt : Int := -9223372036854775808
private def maxInt : Int := 9223372036854775807
private def limits : Limits := ⟨1024 * 1024⟩
private def offsetLimit : Int := Int.ofNat (8 * limits.maxBulkLen)

private abbrev Sample := List Bytes × (Store → Json × Store)

private def data (args : List Bytes) (command : Silmaril.Servers.Redis.Data.Command) : Sample :=
  (args, fun store =>
    let (response, next) := Silmaril.Servers.Redis.Data.step limits store command
    (jsonResponse (fun _ => "unexpected setup error") response, next))

private def set (key : Key) (value : Bytes) : Sample :=
  data [bytes "SET", key, value] (.set key value)

private def lpush (key : Key) : Sample :=
  data [bytes "LPUSH", key, [13, 10]] (.lpush key [13, 10] [])

private def hset (key : Key) : Sample :=
  ([bytes "HSET", key, [2], [13, 10], [1], []], fun store =>
    match Silmaril.Servers.Redis.Data.Hash.execute store (.hset key ([2], [13, 10]) [([1], [])]) with
    | .ok (.exact reply, next) => (jsonReply reply, next)
    | _ => (.str "unexpected HSET result", store))

private def bitmap (command : Command) : Sample :=
  (argv command, fun store =>
    let (response, next) := Silmaril.Servers.Redis.Data.Bitmaps.step limits store command
    (jsonResponse (errorText command) response, next))

private def bitmaps (commands : List Command) : List Sample := commands.map bitmap

private def cases : List Sample :=
  let sample : Bytes := [129, 240, 0, 255]
  let ranges : List Command := [RangeUnit.byte, .bit].flatMap fun unit =>
    [(0, 0), (0, -1), (7, 11), (7, 12), (12, 11), (-4, -1), (-100, -101),
     (minInt, maxInt), (minInt - 1, 0), (0, maxInt + 1)].flatMap fun (start, stop) =>
      let range : Range := ⟨start, stop, unit⟩
      [.bitcount k (some range), .bitpos k 0 (.bounded range), .bitpos k 1 (.bounded range)]
  bitmaps [.getbit k 0, .getbit k (-1), .getbit k (offsetLimit - 1), .getbit k offsetLimit,
   .getbit k (maxInt + 1), .setbit k offsetLimit 0, .bitcount k none,
   .bitpos k 0 (.bounded ⟨99, 0, .byte⟩), .bitpos k 1 .whole,
   .setbit k 17 0, .setbit k 0 1, .setbit k 7 1, .setbit k 7 0, .setbit k 32 1,
   .getbit k 0, .getbit k 7, .getbit k 8, .getbit k 32, .getbit k 40] ++
  [set k sample] ++
  bitmaps ([.bitcount k none, .bitpos k 1 .whole, .bitpos k 0 .whole,
    .bitpos k 0 (.from (-1)), .bitpos k 0 (.from 4)] ++ ranges) ++
  [set k [], bitmap (.bitpos k 0 .whole), bitmap (.bitpos k 0 (.bounded ⟨0, 8, .bit⟩)),
   bitmap (.bitcount k none), set k (bytes "123"),
   bitmap (.getbit k 2), bitmap (.bitcount k none), bitmap (.setbit k 0 1),
   set k sample, lpush l, lpush dest] ++
  bitmaps [.getbit l 0, .getbit l offsetLimit, .setbit l 0 0, .setbit l 0 (-1),
   .setbit l 0 (maxInt + 1), .setbit l (-1) 2, .bitcount l none,
   .bitcount l (some ⟨minInt - 1, 1, .byte⟩), .bitpos l 0 .whole,
   .bitpos l 2 (.from (maxInt + 1)), .bitpos l (maxInt + 1) .whole,
   .bitop .not dest l [k], .bitop .diff dest l [], .bitop .diff1 dest l [],
   .bitop .andor dest l [], .bitop .or dest k [l], .bitop .or dest k [],
   .bitop .not dest missing []] ++
  [set l [3], set dest []] ++
  bitmaps ([Operation.and, .or, .xor, .diff, .diff1, .andor, .one].flatMap fun op =>
    [.bitop op dest k [l, missing], .bitop op dest missing [l, k],
     .bitop op dest k [k, k, l]]) ++
  bitmaps [.bitop .not k k [], .bitop .xor l k [l, k], .bitop .and dest k [missing],
   .bitop .one dest l [], .bitop .or dest missing []] ++
  [hset dest] ++
  bitmaps [.getbit dest 0, .setbit dest 0 1, .bitcount dest none, .bitpos dest 0 .whole,
    .bitop .not k dest [], .bitop .or dest k [dest], .bitop .or dest missing []] ++
  [hset dest, bitmap (.bitop .or dest k [])]

public def main : IO Unit := do
  let mut store := Store.empty
  for (args, advance) in cases do
    let (reply, next) := advance store
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (args.map jsonBytes)),
      ("reply", reply),
      ("store", toJson (keys.map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
