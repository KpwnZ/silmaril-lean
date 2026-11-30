module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Arrays.Defs
import Silmaril.Servers.Redis.Data.SortedSets.Defs
meta import Silmaril.Servers.Redis.Data.Arrays.Defs
meta import Silmaril.Servers.Redis.Data.SortedSets.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Error Reply Response Store Value)
open Silmaril.Servers.Redis.Data.SortedSets

private def bytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)
private def token (text : String) : Json := bytes text.toUTF8.data.toList

private def scoreArg (bits : UInt64) (exclusive : Bool := false) : Json :=
  Json.mkObj [("binary64", toJson bits.toNat), ("exclusive", toJson exclusive)]

private def boundArg (bound : ScoreBound) : Json := scoreArg bound.score.bits bound.exclusive

private def argv : Command → List Json
  | .zadd k opts first more =>
    [token "ZADD", bytes k] ++
      ([(opts.nx, "NX"), (opts.xx, "XX"), (opts.ch, "CH"), (opts.gt, "GT"),
        (opts.lt, "LT"), (opts.incr, "INCR")].filterMap fun (enabled, word) =>
          if enabled then some (token word) else none) ++
      (first :: more).flatMap fun (bits, member) => [scoreArg bits, bytes member]
  | .zcard k => [token "ZCARD", bytes k]
  | .zscore k m => [token "ZSCORE", bytes k, bytes m]
  | .zmscore k m ms => token "ZMSCORE" :: bytes k :: (m :: ms).map bytes
  | .zrank k m withScore => [token "ZRANK", bytes k, bytes m] ++
      (if withScore then [token "WITHSCORE"] else [])
  | .zrevrank k m withScore => [token "ZREVRANK", bytes k, bytes m] ++
      (if withScore then [token "WITHSCORE"] else [])
  | .zrem k m ms => token "ZREM" :: bytes k :: (m :: ms).map bytes
  | .zcount k min max => [token "ZCOUNT", bytes k, boundArg min, boundArg max]
  | .zrange k range rev withScores =>
    [token "ZRANGE", bytes k] ++ (match range with
      | .rank start stop => [token (toString start), token (toString stop)]
      | .score first last => [boundArg first, boundArg last, token "BYSCORE"]) ++
      (if rev then [token "REV"] else []) ++ (if withScores then [token "WITHSCORES"] else [])

private def jsonScore (value : Score) : Json := Json.mkObj [("binary64", toJson value.bits.toNat)]

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .bulk value => Json.mkObj [("bulk", bytes value)]
  | .integer value => toJson value
  | .score value => jsonScore value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .status text => .str text

private def jsonError : Error → String
  | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger => "ERR value is not an integer or out of range"
  | .invalidScore => "ERR value is not a valid float"
  | .nanScoreResult => "ERR resulting score is not a number (NaN)"
  | .zaddNXAndXX => "ERR XX and NX options at the same time are not compatible"
  | .zaddNXGTOrLT => "ERR GT, LT, and/or NX options at the same time are not compatible"
  | .zaddIncrArity => "ERR INCR option supports a single increment-element pair"
  | .offsetOutOfRange => "ERR offset is out of range"
  | .stringTooLarge => "ERR string exceeds maximum allowed size (proto-max-bulk-len)"
  | reason => s!"unexpected sorted-set error: {repr reason}"

private def jsonResponse : Response → Json
  | .ok reply => jsonReply reply
  | .error reason => Json.mkObj [("error", .str (jsonError reason))]

private def jsonValue (store : Store) (key : Key) : Json :=
  match store key with
  | none => .null
  | some (.string value) => Json.mkObj [("string", bytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map bytes))]
  | some (.hash hash) => Json.mkObj [("hash", toJson (hash.entries.map fun (field, value) =>
      [bytes field, bytes value]))]
  | some (.memberSet set) => Json.mkObj [("set", toJson (set.members.map bytes))]
  | some (.sortedSet _) =>
    Json.mkObj [("sortedSet", jsonResponse (step store (.zrange key (.rank 0 (-1)) false true)).1)]
  | some (.array array) => Json.mkObj [("array", toJson (array.entries.map fun (index, slot) =>
      [toJson index, bytes slot]))]
  | some (.stream stream) => Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (bytes field, bytes value)))),
      ("lastGenerated", .str stream.lastGenerated.token)]

private def k : Key := [0, 255]
private def w : Key := []
private def s : Key := [115]
private def l : Key := [108]
private def a : Key := [97]
private def zero : Score := ⟨0, by decide, by decide⟩
private def one : Score := ⟨0x3ff0000000000000, by decide, by decide⟩
private def two : Score := ⟨0x4000000000000000, by decide, by decide⟩
private def negInf : Score := ⟨0xfff0000000000000, by decide, by decide⟩
private def posInf : Score := ⟨0x7ff0000000000000, by decide, by decide⟩
private def negZero : UInt64 := 0x8000000000000000
private def nan : UInt64 := 0x7ff8000000000000
private def minInt : Int := -9223372036854775808
private def maxInt : Int := 9223372036854775807

private def commands : List Command :=
  [.zcard k, .zscore k [], .zmscore k [] [[255], []],
   .zrank k [] false, .zrank k [] true, .zrevrank k [] false, .zrevrank k [] true,
   .zcount k ⟨negInf, false⟩ ⟨posInf, false⟩, .zrange k (.rank 0 (-1)) false true, .zrem k [] [],
   .zadd k {xx := true} (one.bits, []) [], .zadd k {xx := true, incr := true} (one.bits, []) [],
   .zadd k {} (one.bits, []) [(nan, [1])],
   .zadd k {} (posInf.bits, [2]) [(negInf.bits, []), (one.bits, [255]), (one.bits, [0, 255]),
     (one.bits, [0]), (negZero, [7]), (0, [8]), (1, [9])],
   .zcard k, .zscore k [7], .zadd k {ch := true} (0, [7]) [(negZero, [8])],
   .zmscore k [255] [[2], [1], [], [7], [255]],
   .zrank k [0, 255] false, .zrank k [0, 255] true, .zrevrank k [0, 255] true, .zrevrank k [] false,
   .zrank k [99] false, .zrank k [99] true, .zrevrank k [99] false, .zrevrank k [99] true,
   .zrange k (.rank minInt maxInt) false true, .zrange k (.rank (-4) (-2)) true false,
   .zrange k (.rank 0 (-100)) false false, .zrange k (.rank (-100) 0) false true,
   .zrange k (.rank 4 3) false true, .zrange k (.rank maxInt maxInt) true true,
   .zrange k (.rank 0 (maxInt + 1)) false false, .zrange s (.rank (minInt - 1) 0) true false,
   .zcount k ⟨negInf, false⟩ ⟨posInf, false⟩, .zcount k ⟨negInf, true⟩ ⟨posInf, true⟩,
   .zcount k ⟨zero, false⟩ ⟨zero, false⟩, .zcount k ⟨one, true⟩ ⟨one, false⟩,
   .zcount k ⟨posInf, false⟩ ⟨posInf, false⟩, .zcount k ⟨two, false⟩ ⟨one, false⟩,
   .zrange k (.score ⟨zero, true⟩ ⟨one, false⟩) false true,
   .zrange k (.score ⟨one, false⟩ ⟨zero, true⟩) true true,
   .zrange k (.score ⟨posInf, true⟩ ⟨zero, false⟩) true false,
   .zrange k (.score ⟨posInf, false⟩ ⟨negInf, false⟩) false true,
   .zrange k (.score ⟨one, true⟩ ⟨one, false⟩) false true,
   .zadd k {ch := true} (one.bits, [3]) [(two.bits, [3]), (two.bits, [3]), (one.bits, [3])],
   .zadd k {} (two.bits, [3]) [(one.bits, [3]), (one.bits, [4])],
   .zadd k {nx := true, ch := true} (two.bits, [3]) [(0, [5]), (one.bits, [5])],
   .zadd k {xx := true, gt := true, ch := true} (two.bits, [3]) [(one.bits, [4]), (two.bits, [6])],
   .zadd k {xx := true, lt := true, ch := true} (one.bits, [3]) [(two.bits, [4]), (two.bits, [6])],
   .zadd k {gt := true, ch := true} (two.bits, [6]) [(one.bits, [3])],
   .zadd k {lt := true} (two.bits, [10]) [(0, [6])],
   .zadd k {nx := true, xx := true, gt := true} (nan, []) [],
   .zadd k {nx := true, gt := true} (one.bits, []) [], .zadd k {nx := true, lt := true} (one.bits, []) [],
   .zadd k {gt := true, lt := true} (one.bits, []) [],
   .zadd k {incr := true} (nan, []) [(one.bits, [3])],
   .zadd k {nx := true, incr := true} (negInf.bits, [2]) [],
   .zadd k {gt := true, incr := true} (negInf.bits, [2]) [],
   .zadd k {gt := true, incr := true} (one.bits, [2]) [],
   .zadd k {lt := true, incr := true} (one.bits, []) [],
   .zadd k {lt := true, incr := true} (one.bits, [3]) [],
   .zadd k {gt := true, xx := true, incr := true, ch := true} (one.bits, [3]) [],
   .zadd k {ch := true, incr := true} (0, [3]) [],
   .zadd k {nx := true, incr := true} (negZero, [11]) [],
   .zadd w {} (0x4340000000000000, [0]) [(0x7fefffffffffffff, [1]), (1, [2])],
   .zadd w {incr := true} (one.bits, [0]) [], .zadd w {incr := true} (one.bits, [0]) [],
   .zadd w {incr := true} (0x7fefffffffffffff, [1]) [],
   .zadd w {incr := true} (1, [2]) [], .zadd w {incr := true} (0x8000000000000002, [2]) [],
   .zrem k [255] [[255], [0, 255], [12]], .zcard k,
   .zrem k [] [[0], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11]], .zcard k,
   .zadd k {xx := true} (one.bits, [0]) [], .zadd k {} (one.bits, []) [], .zrem k [] [[]],
   .zrem w [0] [[1], [2]],
   .zadd s {} (nan, []) [], .zadd s {xx := true} (one.bits, []) [], .zcard s,
   .zscore s [], .zmscore l [] [[0]], .zrank s [] true, .zrevrank l [] false, .zrem l [] [],
   .zcount l ⟨zero, false⟩ ⟨one, true⟩, .zrange l (.rank 0 (-1)) true false,
   .zrange s (.score ⟨zero, false⟩ ⟨one, false⟩) false true,
   .zcard a, .zadd a {} (one.bits, []) []]

public def main : IO Unit := do
  let initial := (Store.empty.setString s [0, 255]).write l (some (.list [] [[13, 10]]))
  let (.ok (.integer 2), seeded) :=
    Silmaril.Servers.Redis.Data.Arrays.step initial (.armset a 2 [] [(8, [0, 255])])
    | throw (IO.userError "array setup failed")
  let mut store := seeded
  for command in commands do
    let (reply, next) := step store command
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (argv command)),
      ("reply", jsonResponse reply),
      ("store", toJson ([k, w, s, l, a].map fun key =>
        Json.mkObj [("key", bytes key), ("value", jsonValue store key)]))
    ]).compress
