module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Defs
meta import Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.Data.Hash.Counted (Condition)
open Silmaril.Servers.Redis.Data.Hash.CountedDeadlines
open Silmaril.Servers.Redis.Data.Hash.Deadlines (Binding Slot maxDeadline)

private def key : Bytes := [107]
private def a : Bytes := [0, 255]
private def b : Bytes := []
private def c : Bytes := [99]
private def missing : Bytes := [109]
private def wrong : Slot := .other (.string [42]) (by simp)
private def empty : Slot := .hash ⟨[], by simp⟩
private def plain : Slot := .hash ⟨[(a, ⟨[], none⟩)], by simp⟩
private def stale : Binding := ⟨[13], some ⟨999, by decide⟩⟩
private def future : Binding := ⟨[255], some ⟨maxDeadline, by decide⟩⟩
private def mixed : Slot := .hash ⟨[(a, stale), (b, future), (c, ⟨[], none⟩)], by decide⟩
private def justStale : Slot := .hash ⟨[(a, stale)], by simp⟩
private def cutoff : Timestamp := ⟨1000, by decide⟩
private def latest : Timestamp := ⟨maxDeadline, le_rfl⟩
private def zero : Timestamp := ⟨0, Nat.zero_le _⟩

private structure Case where
  name : String
  slot : Slot
  command : Command

private def cases : List Case :=
  [⟨"persist absent", empty, .hgetex .persist a [a, b]⟩,
   ⟨"persist plain", plain, .hgetex .persist a [missing, a]⟩,
   ⟨"persist mixed", mixed, .hgetex .persist b [a, missing, b]⟩,
   ⟨"persist last stale", justStale, .hgetex .persist a [a]⟩,
   ⟨"get pxat future and skip stale", mixed, .hgetex (.pxat latest) a [c, a, c]⟩,
   ⟨"get pxat zero keeps other fields", mixed, .hgetex (.pxat zero) b [b, missing]⟩,
   ⟨"get pxat equality returns once and removes key", plain, .hgetex (.pxat cutoff) a [a]⟩,
   ⟨"get wrong type", wrong, .hgetex (.pxat latest) a []⟩,
   ⟨"set wrong type", wrong, .hsetex .unconditional .keepTTL (a, []) []⟩,
   ⟨"keep on plain listpack", plain, .hsetex .fxx .keepTTL (a, [1]) [(a, [2])]⟩,
   ⟨"keep live and insert persistent", mixed, .hsetex .unconditional .keepTTL (b, [1])
       [(b, [2]), (missing, [3])]⟩,
   ⟨"keep physical stale deadline", justStale, .hsetex .unconditional .keepTTL (a, [1]) []⟩,
   ⟨"fnx duplicates check original absence", empty, .hsetex .fnx (.pxat latest) (a, [1]) [(a, [2])]⟩,
   ⟨"fnx drops stale before keep", justStale, .hsetex .fnx .keepTTL (a, [1]) [(a, [2])]⟩,
   ⟨"fnx rejects after stale cleanup", mixed, .hsetex .fnx (.pxat latest) (a, [1]) [(b, [2])]⟩,
   ⟨"fxx denies missing hash", empty, .hsetex .fxx .keepTTL (a, [1]) []⟩,
   ⟨"fxx denies stale and removes key", justStale, .hsetex .fxx .keepTTL (a, [1]) [(missing, [2])]⟩,
   ⟨"fxx short-circuits before stale", justStale, .hsetex .fxx .keepTTL (missing, [2]) [(a, [1])]⟩,
   ⟨"fxx duplicate write at future deadline", mixed, .hsetex .fxx (.pxat latest) (b, [1]) [(b, [2])]⟩,
   ⟨"fxx duplicate write at cutoff", plain, .hsetex .fxx (.pxat cutoff) (a, [1]) [(a, [2])]⟩,
   ⟨"set past deadline on absent key", empty, .hsetex .unconditional (.pxat zero) (a, [1]) []⟩,
   ⟨"set new deadline replaces stale", mixed, .hsetex .unconditional (.pxat latest) (a, [1]) []⟩]

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def pxat (time : Timestamp) : List Bytes := [bytes "PXAT", bytes (toString time.val)]

private def block (count : Nat) (args : List Bytes) : List Bytes :=
  bytes "FIELDS" :: bytes (toString count) :: args

private def conditionArgs : Condition → List Bytes
  | .unconditional => []
  | .fnx => [bytes "FNX"]
  | .fxx => [bytes "FXX"]

private def argv : Command → List Bytes
  | .hgetex option first more =>
    let args := match option with
      | .persist => [bytes "PERSIST"]
      | .pxat time => pxat time
    [bytes "HGETEX", key] ++ args ++ block (more.length + 1) (first :: more)
  | .hsetex condition option first more =>
    let args := match option with
      | .keepTTL => [bytes "KEEPTTL"]
      | .pxat time => pxat time
    [bytes "HSETEX", key] ++ conditionArgs condition ++ args ++
      block (more.length + 1) ((first :: more).flatMap fun (field, value) => [field, value])

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonSlot : Slot → Json
  | .other _ _ => .str "wrong-type"
  | .hash fields => Json.arr <| fields.entries.toArray.map fun (field, binding) =>
    Json.arr #[jsonBytes field, jsonBytes binding.value, toJson (binding.deadline.map Subtype.val)]

private def jsonReply : Reply → Json
  | .null => .null
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)
  | .ok => .str "OK"
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .status text => .str text
  | .score value => Json.mkObj [("binary64", toJson value.bits.toNat)]

private def jsonCase (test : Case) : Json :=
  let (response, next) := step cutoff.val test.slot test.command
  let reply := match response with
    | .ok value => jsonReply value
    | .error .wrongType => Json.mkObj [("error", .str "wrongType")]
    | .error err => Json.mkObj [("error", .str (reprStr err))]
  Json.mkObj [("name", .str test.name), ("argv", toJson ((argv test.command).map jsonBytes)),
    ("selected", toJson (test.command.selects.map jsonBytes)), ("now", toJson cutoff.val),
    ("initial", jsonSlot test.slot), ("reply", reply), ("next", jsonSlot next)]

public def main : IO Unit :=
  for test in cases do
    IO.println (jsonCase test).compress
