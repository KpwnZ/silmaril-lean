module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.HyperLogLog.Defs
meta import Silmaril.Servers.Redis.WireExec.HyperLogLog.Defs

open Lean (Json toJson)
open Silmaril.Servers Silmaril.Servers.Redis
open ListArgv (ascii)
open WireHistory (Slot)
open WireHistory.HyperLogLog (Request Response pfaddStep)
open WireHistory.PackedBitfields (HandlerError packedError)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]

private def replyJson : Data.Reply → Json
  | .null => .null
  | .ok => .str "OK"
  | .integer value => toJson value
  | .bulk value => bulk value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => replyJson item)
  | reply => .str s!"unexpected fixture success {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => .ok (replyJson reply)
  | .error reason => do
    let message ← match reason with
      | .inherited (.inherited .wrongType) =>
        pure "WRONGTYPE Operation against a key holding the wrong kind of value"
      | .inherited (.inherited .invalidHyperLogLogString) =>
        pure "WRONGTYPE Key is not a valid HyperLogLog string value."
      | .invalidEncoding =>
        pure "ERR Invalid bitfield type. Use something like i16 u8. Note that u64 is not supported but i64 is."
      | _ => throw s!"unexpected fixture error {repr reason}"
    return Json.mkObj [("error", .str message)]

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some (.hash fields) =>
    .ok (Json.mkObj [("hash", toJson (fields.entries.map fun (key, value) => [octets key, octets value]))])
  | some (.array array) =>
    .ok (Json.mkObj [("array", toJson (array.entries.map fun (index, value) => [toJson index, octets value]))])
  | some value => .error s!"unexpected fixture value {repr value}"

private def header : Bytes := [72, 89, 76, 76, 1, 222, 0, 255, 17, 2, 3, 4, 5, 6, 7, 8]
private def rank51AtEnd : Bytes := [34, 149, 231, 118, 220, 21, 202, 63]
private def rank1AtStart : Bytes := [10, 18, 190, 195, 181, 95, 104, 53]
private def higherRankAtEmptyIndex : Bytes := [213, 34, 187, 136, 237, 189, 64, 76]
private def k : Key := [0, 255, 13, 10]
private def edge := ascii "edge"
private def cells := ascii "cells"
private def hash := ascii "hash"
private def list := ascii "list"
private def invalid := ascii "invalid"
private def corrupt := ascii "corrupt"
private def never := ascii "never"

private def cmd (word : String) (key : Key) (args : List Bytes := []) : List Bytes :=
  ascii word :: key :: args

private def add (key : Key) (elements : List Bytes) := cmd "pFaDd" key elements
private def magicByte (key : Key) := cmd "BITFIELD_RO" key (["GET", "u8", "0"].map ascii)

private def commands : List (List Bytes) :=
  [cmd "GET" k, add k [], cmd "GET" k, add k [],
   add k [[]], cmd "GET" k, add k [[], []], magicByte k,
   add k [higherRankAtEmptyIndex], add k [[0, 255, 13, 10], ascii "with space", [34, 92]],
   add k [rank51AtEnd, rank51AtEnd], cmd "GET" k,
   add edge [rank1AtStart], cmd "GET" edge,
   add [] (List.replicate 129 (ascii "repeat") ++ [[]]), cmd "GET" [],
   cmd "RPUSH" list [ascii "before"], add list [[]],
   cmd "BITFIELD_RO" list (["GET", "u64", "0"].map ascii),
   add list [], cmd "RPUSH" list [ascii "after"], cmd "LRANGE" list (["0", "-1"].map ascii),
   cmd "SET" invalid [ascii "123"], add invalid [], add invalid [[255]],
   cmd "SET" invalid [(header.set 4 0) ++ [127, 255]], add invalid [[]],
   cmd "SET" invalid [(header.set 4 2) ++ [127, 255]], add invalid [],
   cmd "SET" corrupt [header ++ [127]], add corrupt [], cmd "GET" corrupt,
   cmd "SET" corrupt [header ++ [87, 49, 132, 104, 204]], add corrupt [[]],
   add corrupt [higherRankAtEmptyIndex], cmd "GET" corrupt,
   cmd "ARSET" cells [ascii "2", []], add cells [[]], cmd "ARGET" cells [ascii "2"],
   cmd "HINCRBY" hash (["f", "2"].map ascii), add hash [], cmd "HINCRBY" hash (["f", "-1"].map ascii),
   cmd "DEL" invalid, add invalid [rank51AtEnd], magicByte invalid]

private def keys : List Key := ((commands.filterMap (·[1]?)) ++ [never]).eraseDups

private def snapshot (store : Data.Store) : Except String Json := do
  return toJson (← keys.mapM fun key => do return [octets key, ← valueJson (store key)])

private def limits : Data.Limits := ⟨1048576⟩

/-- Interpret only the deterministic handler cases used by this fixture. -/
private def fixtureStep (sparseMaxBytes : Nat) (store : Data.Store) :
    Request → Option (Response × Data.Store)
  | .inr request => pfaddStep limits sparseMaxBytes store request
  | .inl (.inr request) =>
    let (reply, next) := Data.PackedBitfields.step limits store request
    some (reply.mapError packedError, next)
  | .inl (.inl (.inr request)) =>
    let (reply, next) := Data.Arrays.step store request
    some (reply.mapError (HandlerError.inherited ∘ WireHistory.Arrays.arrayError), next)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl request))))))) =>
    match WireHistory.stepWith limits store request [] with
    | some (.ok (.exact reply), next) => some (.ok reply, next)
    | some (.error reason, next) => some (.error (.inherited (.inherited reason)), next)
    | _ => none
  | _ => none

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def escaped (byte : UInt8) : Bytes :=
  if 0x20 ≤ byte && byte < 0x7f && byte != 0x22 && byte != 0x5c then [byte]
  else
    let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
    [0x5c, 0x78, hex (byte / 16), hex (byte % 16)]

private def frame (inline : Bool) (args : List Bytes) : Bytes :=
  if inline then
    List.intercalate [0x20] (args.map fun arg => [0x22] ++ arg.flatMap escaped ++ [0x22]) ++ line ""
  else
    line s!"*{args.length}" ++ args.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private def inlinePrefix : Bytes :=
  ascii "PFADD cap" ++ List.replicate (Wire.Inline.maxPrefixLength - 10) 0x20

private def inlineCap : Bytes := inlinePrefix ++ line ""

private def checkFrameBounds : Except String Unit := do
  let suffix := frame true (cmd "GET" k)
  let .ok (.ok (.inr (.pfadd key [])), rest) := WireHistory.HyperLogLog.decodeFrame (inlineCap ++ suffix)
    | throw "the inclusive inline prefix limit rejected PFADD"
  unless key == ascii "cap" && rest == suffix do throw "incorrect inclusive-limit result"
  let .error .invalid := WireHistory.HyperLogLog.decodeFrame (inlinePrefix ++ [0x20] ++ line "")
    | throw "the inline prefix limit did not reject one extra octet"
  let .error .invalid := WireHistory.HyperLogLog.decodeFrame (line "*2147483648")
    | throw "multibulk argument count exceeded INT_MAX"
  let .error .invalid := WireHistory.HyperLogLog.decodeFrame (line "*2" ++ line "$536870913")
    | throw "multibulk declared bulk length exceeded 512 MiB"

private def queueSlots : List Slot :=
  commands.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def fixture (inline : Bool) (sparseMaxBytes : Nat) : Except String Json := do
  let frames := commands.map (frame inline)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let multiSlot : Slot := ⟨5, 0, 1⟩
  let execSlot : Slot := ⟨9, 2 + 2 * commands.length, 3 + 2 * commands.length⟩
  let some plain := WireHistory.HyperLogLog.decodeLog 0 body queueSlots
    | throw "unbatched fixture rejected"
  let tx : WireExec.ClientLog := ⟨0, multi ++ body ++ exec, .transaction [] multiSlot queueSlots execSlot []⟩
  let some ⟨[], some batch, []⟩ := WireExec.HyperLogLog.decodeClient tx
    | throw "clean EXEC fixture rejected"
  unless plain.map Invocation.id == queueSlots.map Slot.id &&
      batch.queued.map Invocation.id == queueSlots.map Slot.id &&
      batch.fifo == plain.map Invocation.command && (batch.call 0).id == execSlot.id do
    throw "incorrect occurrence IDs or FIFO requests"
  let mut store := Data.Store.empty
  let mut steps := #[]
  let mut responses := []
  for (bytes, call) in frames.zip plain do
    let .ok (.ok request, suffix) := WireHistory.HyperLogLog.decodeFrame (bytes ++ exec)
      | throw "could not decode frame with suffix"
    unless request == call.command && suffix == exec do throw "incorrect command or suffix"
    let some (response, next) := fixtureStep sparseMaxBytes store call.command
      | throw s!"fixture left the deterministic handler domain at {repr call.command}"
    store := next
    responses := response :: responses
    steps := steps.push (Json.mkObj [("bytes", octets bytes), ("reply", ← responseJson response),
      ("store", ← snapshot store)])
  let recorded (items : List Response) (id : Nat) : WireExec.HyperLogLog.FrameReply :=
    if id = multiSlot.id then .multiOK else if id = execSlot.id then .exec items else .queued
  let occurrences := batch.occurrences responses.reverse
  let slotReplies ← occurrences.mapM fun (_, op) => responseJson op.resp
  let expectedReplies ← responses.reverse.mapM responseJson
  unless (occurrences.map Prod.fst == queueSlots.map Slot.id) &&
      slotReplies == expectedReplies &&
      (WireExec.HyperLogLog.complete [tx] (recorded responses.reverse)).isSome &&
      (WireExec.HyperLogLog.complete [tx] (recorded responses.tail.reverse)).isNone do
    throw "incorrect EXEC slots or reply arity"

  let short := frame inline [ascii "pFaDd"]
  let .ok (.error (.inr .wrongArity), rest) := WireHistory.HyperLogLog.decodeFrame (short ++ exec)
    | throw "keyless PFADD must be an argv rejection"
  unless rest == exec do throw "keyless PFADD consumed the suffix"
  let rejected : WireExec.ClientLog :=
    ⟨0, multi ++ short ++ exec, .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨9, 4, 5⟩ []⟩
  unless (WireExec.HyperLogLog.decodeClient rejected).isNone do throw "EXEC admitted keyless PFADD"
  let suffixed := frame inline [ascii "PFADD\x00suffix", never]
  let .ok (.error (.inl _), rest) := WireHistory.HyperLogLog.decodeFrame (suffixed ++ exec)
    | throw "NUL-suffixed command name selected PFADD"
  unless rest == exec do throw "unselected command consumed the suffix"

  return Json.mkObj [("encoding", .str (if inline then "inline" else "multibulk")),
    ("sparseMaxBytes", toJson sparseMaxBytes), ("steps", toJson steps),
    ("multi", octets multi), ("exec", octets exec), ("discard", octets (frame inline [ascii "DISCARD"])),
    ("inlineCap", if inline then octets inlineCap else .null), ("keyless", octets short), ("suffixed", octets suffixed), ("keys", toJson (keys.map octets))]

public def main : IO Unit := do
  if let .error reason := checkFrameBounds then throw (IO.userError reason)
  for sparseMaxBytes in [0, 20, 21, 3000, 9223372036854775807] do
    for inline in [false, true] do
      match fixture inline sparseMaxBytes with
      | .ok json => IO.println json.compress
      | .error reason => throw (IO.userError reason)
