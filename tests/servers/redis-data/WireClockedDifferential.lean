module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireHistory.Clocked.Thms
meta import Silmaril.Servers.Redis.WireHistory.Clocked.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Limits Reply Store Value)
open Silmaril.Servers.Redis.Data.ClockedStore (Database Response)
open Silmaril.Servers.Redis.ListArgv (ascii)
open Silmaril.Servers.Redis.WireHistory.Clocked (Schedule runWire)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def score (bits : UInt64) : Json := Json.mkObj [("binary64", toJson bits.toNat)]

private def replyJson : Reply → Except String Json
  | .ok => .ok (.str "OK")
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | .array replies => do return toJson (← replies.mapM replyJson)
  | .score value => .ok (score value.bits)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error error =>
    let name := match error with
      | .data .wrongType => "wrongType"
      | .data .invalidInteger => "invalidInteger"
      | .data .offsetOutOfRange => "offsetOutOfRange"
      | .data .stringTooLarge => "stringTooLarge"
      | .integerOutOfRange => "integerOutOfRange"
      | .invalidExpireTime => "invalidExpireTime"
      | .option (.unsupported _) => "unsupportedOption"
      | _ => ""
    if name.isEmpty then .error s!"unexpected fixture error {repr error}"
    else .ok (Json.mkObj [("handlerError", toJson name)])

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some (.sortedSet set) => .ok (Json.mkObj [("sortedSet", toJson
      (set.entries.map fun entry => [bulk entry.member, score entry.score.bits]))])
  | some _ => .error "unexpected fixture value"

private def binaryKey : Key := [255, 0]
private def listKey : Key := ascii "list"
private def sortedKey : Key := ascii "sorted"
private def member : Bytes := [0, 255, 10]

private def initial : Database :=
  let zero : Silmaril.Servers.Redis.Data.SortedSets.Score := ⟨0, by decide, by decide⟩
  let set := Value.sortedSet ⟨[⟨member, zero⟩], by decide, by decide⟩
  Database.ofStore ⟨1000, by decide⟩ (Store.empty.write sortedKey (some set))

private def resp (argv : List Bytes) : Bytes :=
  ascii s!"*{argv.length}\r\n" ++ argv.flatMap fun arg => ascii s!"${arg.length}\r\n" ++ arg ++ ascii "\r\n"

private def frames (deadline : Nat) : List Bytes :=
  let absolute := ascii (toString deadline)
  [
    resp [ascii "sEt", binaryKey, [0, 255, 13, 10]],
    resp [ascii "PEXPIREAT", binaryKey, absolute, ascii "nx" ++ [0, 255]],
    resp [ascii "APPEND", binaryKey, [255]],
    ascii "SuBsTr \"\\xff\\x00\" -2 -1\r\n",
    resp [ascii "SETRANGE", binaryKey, ascii "1", [0, 10]],
    resp [ascii "GET", binaryKey],
    resp [ascii "PEXPIRETIME", binaryKey],
    resp [ascii "EXPIRETIME", binaryKey],
    resp [ascii "GETRANGE", binaryKey, ascii "0", ascii "9223372036854775808"],
    resp [ascii "SETRANGE", binaryKey, ascii "-1", [0]],
    resp [ascii "SETRANGE", binaryKey, ascii "9223372036854775807", [0]],
    resp [ascii "PEXPIRE", binaryKey, ascii "bad", ascii "UNKNOWN" ++ [0, 255]],
    resp [ascii "PEXPIRE", binaryKey, ascii "bad"],
    resp [ascii "EXPIRE", binaryKey, ascii "9223372036854776"],
    ascii "LPUSH list \"\\x00\\xff\" second\n",
    ascii "GET list\n",
    ascii "LPOP list\r\n",
    resp [ascii "EXPIREAT", listKey, ascii (toString (deadline / 1000))],
    ascii "PEXPIRETIME list\n",
    ascii "SET list replacement\n",
    ascii "PTTL list\n",
    resp [ascii "PEXPIREAT", sortedKey, absolute],
    resp [ascii "ZSCORE", sortedKey, member],
    resp [ascii "ZMSCORE", sortedKey, member, [], member],
    ascii "ZCOUNT sorted (-inf +inf\n",
    resp [ascii "ZREM", sortedKey, []],
    resp [ascii "ZREM", sortedKey, member, member],
    resp [ascii "PERSIST", binaryKey],
    resp [ascii "TTL", binaryKey],
    ascii "DEL list list sorted\n"
  ]

private def snapshot (db : Database) : Except String Json := do
  let entries ← [binaryKey, listKey, sortedKey].mapM fun key => do
    let value ← valueJson (db.store key)
    let deadline : Int := match db.entries key with
      | none => -2
      | some entry => entry.deadline.elim (-1) (fun when => when.val)
    return Json.mkObj [("key", octets key), ("value", value), ("deadline", toJson deadline)]
  return toJson entries

private def fixture (deadline : Nat) : Except String Json := do
  let requests := frames deadline
  let count := requests.length
  let slots := (List.range count).map fun i => ⟨i, i, count + i⟩
  let schedule : Schedule := List.replicate count (.call 0)
  let some (observations, final) := runWire Limits.default initial
    [⟨0, requests.flatten, slots⟩] schedule | throw "fixture rejected by clocked replay"
  let steps ← observations.mapM fun observation => do
    let some reply := observation.reply | throw "expected a client response"
    return Json.mkObj [("reply", ← responseJson reply), ("retained", ← snapshot observation.after)]
  return Json.mkObj [("frames", toJson (requests.map octets)), ("steps", toJson steps),
    ("final", ← snapshot final)]

public def main (args : List String) : IO Unit := do
  let some deadline := args.head?.bind String.toNat? | throw (IO.userError "expected absolute deadline")
  match fixture deadline with
  | .ok report => IO.println report.compress
  | .error reason => throw (IO.userError reason)
