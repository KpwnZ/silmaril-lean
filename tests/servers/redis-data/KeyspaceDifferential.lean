module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Arrays.Defs
import Silmaril.Servers.Redis.Data.Hash.Defs
import Silmaril.Servers.Redis.Data.Keyspace.Defs
import Silmaril.Servers.Redis.Data.Sets.Defs
import Silmaril.Servers.Redis.Data.SortedSets.Defs
import Silmaril.Servers.Redis.Data.Stream.Defs
meta import Silmaril.Servers.Redis.Data.Arrays.Defs
meta import Silmaril.Servers.Redis.Data.Hash.Defs
meta import Silmaril.Servers.Redis.Data.Keyspace.Defs
meta import Silmaril.Servers.Redis.Data.Sets.Defs
meta import Silmaril.Servers.Redis.Data.SortedSets.Defs
meta import Silmaril.Servers.Redis.Data.Stream.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonResponse : Response → Json
  | .ok .ok => .str "OK"
  | .ok (.status text) => .str text
  | .ok (.bulk value) => Json.mkObj [("bulk", jsonBytes value)]
  | .ok (.integer value) => toJson value
  | .ok reply => Json.mkObj [("unexpectedReply", .str (reprStr reply))]
  | .error reason =>
    let message := match reason with
      | .noSuchKey => "ERR no such key"
      | .sameObject => "ERR source and destination objects are the same"
      | other => s!"unexpected keyspace fixture error: {repr other}"
    Json.mkObj [("error", .str message)]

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

private def argv : Keyspace.Command → List Bytes
  | .exists key more => bytes "EXISTS" :: key :: more
  | .type key => [bytes "TYPE", key]
  | .rename source destination => [bytes "RENAME", source, destination]
  | .renamenx source destination => [bytes "RENAMENX", source, destination]
  | .copy source destination replace =>
    [bytes "COPY", source, destination] ++ (if replace then [bytes "REPLACE"] else [])
  | .unlink key more => bytes "UNLINK" :: key :: more
  | .touch key more => bytes "TOUCH" :: key :: more

private abbrev Case := List Bytes × (Store → Response × Store)

private def keyspace (command : Keyspace.Command) : Case :=
  (argv command, fun store => Keyspace.step store command)

private def foundation (args : List Bytes) (command : Command) : Case :=
  (args, fun store => step .default store command)

private def hset (key : Key) (first : Hash.Field) (more : List Hash.Field) : Case :=
  let args := bytes "HSET" :: key :: (first :: more).flatMap fun (field, value) => [field, value]
  (args, fun store =>
    match Hash.execute store (.hset key first more) with
    | .ok (.exact reply, next) => (.ok reply, next)
    | .error reason => (.error reason, store)
    | .ok _ => (.ok .null, store))

private def a : Key := [0, 255]
private def b : Key := []
private def c : Key := [0, 254]
private def missing : Key := [0]
private def payload : Bytes := [0, 255, 13, 10]
private def streamKey : Key := [0, 253]
private def entry : Stream.Entry := ⟨⟨1, 7⟩, ([], payload), []⟩

private def otherFamilies : List Case := [
  ([bytes "SADD", a, payload], fun store =>
    (Sets.stepWith store (.sadd a payload []) []).getD (.ok .null, store)),
  keyspace (.type a),
  ([bytes "ZADD", b, bytes "1", payload],
    fun store => SortedSets.step store (.zadd b {} (0x3ff0000000000000, payload) [])),
  keyspace (.type b),
  ([bytes "ARSET", c, bytes "2", payload], fun store =>
    let (reply, next) := Arrays.step store (.arset c 2 payload [])
    (.ok (reply.toOption.getD .null), next)),
  keyspace (.type c),
  keyspace (.type streamKey),
  ([bytes "XADD", streamKey, bytes entry.id.token, [], payload],
    fun store => Stream.step store (.xadd streamKey entry)),
  keyspace (.type streamKey),
  ([bytes "XDEL", streamKey, bytes entry.id.token],
    fun store => Stream.step store (.xdel streamKey entry.id [])),
  keyspace (.type streamKey),
  keyspace (.copy streamKey a true),
  keyspace (.type a),
  keyspace (.unlink streamKey []),
  keyspace (.type streamKey)]

private def cases : List Case :=
  ([.exists a [], .touch a [a, missing], .unlink a [a], .type a,
    .rename a a, .renamenx a a, .copy a a false, .copy a a true,
    .rename a missing, .renamenx a missing, .copy a missing false] : List Keyspace.Command).map keyspace ++
  [foundation [bytes "SET", a, payload] (.set a payload),
   foundation [bytes "LPUSH", b, payload, []] (.lpush b payload [[]])] ++
  ([.type a, .type b, .exists a [b, a, missing, b, missing], .touch b [a, b, missing],
    .rename a a, .renamenx b b, .copy a a false, .copy b b true,
    .rename missing a, .renamenx missing a, .copy missing a true,
    .renamenx b a, .copy a b false, .copy b c false] : List Keyspace.Command).map keyspace ++
  [foundation [bytes "LPUSH", b, [255]] (.lpush b [255] []),
   ([bytes "COPY", a, c, bytes "replace", bytes "DB", bytes "0", bytes "REPLACE"],
    fun store => Keyspace.step store (.copy a c true))] ++
  ([.type c, .copy a b true, .renamenx a missing, .type a, .type missing,
    .rename c b, .type c] : List Keyspace.Command).map keyspace ++
  [foundation [bytes "LPUSH", c, []] (.lpush c [] [])] ++
  ([.rename c b, .type b, .unlink b [b, missing, c, a, missing], .type b,
    .exists missing [missing, b], .touch b [missing]] : List Keyspace.Command).map keyspace ++
  [hset a ([], payload) [(payload, [])]] ++
  ([.type a, .exists a [a, b], .copy a b false, .type b] : List Keyspace.Command).map keyspace ++
  [hset a ([], [42]) []] ++
  ([.renamenx b c, .type b, .type c, .rename a c, .type c, .unlink c [a, c],
    .type c] : List Keyspace.Command).map keyspace ++ otherFamilies

public def main : IO Unit := do
  let mut store := Store.empty
  for (args, execute) in cases do
    let (reply, next) := execute store
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (args.map jsonBytes)),
      ("reply", jsonResponse reply),
      ("store", toJson ([a, b, c, missing, streamKey].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
