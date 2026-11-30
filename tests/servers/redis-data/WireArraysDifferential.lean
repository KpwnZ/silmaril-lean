module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Arrays.Thms
import all Silmaril.Servers.Redis.Data.Keyspace.Defs
meta import Silmaril.Servers.Redis.WireExec.Arrays.Defs
meta import Silmaril.Servers.Redis.Data.Keyspace.Defs

open Lean (Json toJson)
open Silmaril.Servers Silmaril.Servers.Redis
open ListArgv (ascii)
open WireExec.Arrays (Request Response)
open WireHistory.Arrays (HandlerError arrayError)
open WireHistory (Slot)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def replyJson : Data.Reply → Except String Json
  | .null => .ok .null
  | .ok => .ok (.str "OK")
  | .status status => .ok (.str status)
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | .array items => do return toJson (← items.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson (request : Request) : Response → Except String Json
  | .ok (.integer n) => .ok <| match request with
    | .inr (.arlen _) => if 2 ^ 63 ≤ n then bulk (ascii (toString n)) else toJson n
    | _ => toJson n
  | .ok reply => replyJson reply
  | .error (.inherited .wrongType) =>
    .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .error .invalidArrayIndex => .ok (errorJson "ERR invalid array index")
  | .error .arrayIndexOverflow => .ok (errorJson "ERR array index overflow")
  | .error .arrayRangeTooLarge => .ok (errorJson "ERR range exceeds maximum of 1000000 items")
  | .error reason => .error s!"unexpected fixture error {repr reason}"

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.array value) =>
    .ok (Json.mkObj [("array", toJson (value.entries.map fun (i, v) => [toJson i, octets v]))])
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.stream stream) => .ok (Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (octets field, octets value)))),
      ("lastGenerated", .str stream.lastGenerated.token)])
  | some value => .error s!"unexpected fixture value {repr value}"

private def binary : Key := [0, 255]
private def copied : Key := ascii "copy"
private def stream : Key := ascii "stream"
private def wrong : Key := ascii "wrong"
private def missing : Key := ascii "missing"

private def snapshot (store : Data.Store) : Except String Json := do
  return toJson (← [binary, [], copied, stream, wrong, missing].mapM fun key => do
    return [octets key, ← valueJson (store key)])

private def argv (command : String) (key : Key) (args : List String := []) : List Bytes :=
  ascii command :: key :: args.map ascii

private def commands : List (List Bytes) :=
  [argv "aRlEn" binary,
   argv "ARCOUNT" binary,
   argv "ARGET" binary ["0"],
   argv "ARMGET" binary ["0", "1", "0"],
   argv "ARGETRANGE" binary ["2", "0"],
   argv "SET" wrong ["string"],
   [ascii "ARSET", binary, ascii "1", [], [0, 13, 10, 34, 92, 255]],
   argv "ARMSET" binary ["6", "first", "1", "", "6", "last"],
   argv "ARMGET" binary ["6", "0", "1", "2", "6"],
   argv "ARGETRANGE" binary ["3", "0"],
   argv "ARGET" binary ["6"],
   argv "GET" binary,
   argv "LPUSH" binary ["x"],
   argv "TYPE" binary,
   argv "GETBIT" binary ["0"],
   argv "XADD" binary ["1-0", "f", "v"],
   argv "ARSET" wrong ["18446744073709551615", "x"],
   argv "ARGET" wrong ["-1"],
   argv "ARMGET" wrong ["-1"],
   argv "ARDEL" wrong ["-1"],
   argv "ARGETRANGE" wrong ["0", "1000000"],
   argv "ARGETRANGE" wrong ["-1", "0"],
   argv "ARGETRANGE" binary ["0", "1000000"],
   argv "ARDEL" binary ["6", "6", "0"],
   argv "ARLEN" binary,
   [ascii "COPY", binary, copied],
   argv "ARDEL" binary ["2", "18446744073709551616"],
   argv "ARMSET" binary ["2", "changed", "18446744073709551615", "bad"],
   argv "ARDELRANGE" binary ["0", "2", "0", "-18446744073709551616"],
   argv "ARDELRANGE" binary ["2", "0", "0", "1"],
   argv "TYPE" binary,
   [ascii "EXISTS", binary, copied],
   argv "ARLEN" copied,
   argv "ARGET" copied ["1"],
   argv "DEL" copied,
   argv "ARSET" [] ["9223372036854775806", "1.25"],
   argv "ARLEN" [],
   argv "ARSET" [] ["9223372036854775807", ""],
   argv "ARLEN" [],
   argv "ARSET" [] ["-9223372036854775808", "bad"],
   argv "ARSET" [] ["-9223372036854775809", "wrap"],
   argv "ARGET" [] ["9223372036854775807"],
   argv "ARSET" [] ["-18446744073709551615", "001"],
   argv "ARSET" [] ["18446744073709551614", "", "overflow"],
   argv "ARSET" [] ["18446744073709551614", ""],
   argv "ARLEN" [],
   argv "ARGETRANGE" [] ["18446744073709551614", "18446744073709551613"],
   argv "ARDELRANGE" [] ["18446744073709551614", "9223372036854775807"],
   argv "ARCOUNT" [],
   [ascii "RENAME", [], copied],
   argv "XADD" stream ["1-0", "f", "v"],
   argv "XLEN" stream,
   argv "SET" binary ["keep"]]

private def inherited (result : Data.Response × Data.Store) : Except String (Response × Data.Store) :=
  .ok (result.1.mapError HandlerError.inherited, result.2)

/-- Executable typed handlers for the deterministic commands exercised by this fixture. -/
private def sampleStep (store : Data.Store) : Request → Except String (Response × Data.Store)
  | .inr request =>
    let (reply, next) := Data.Arrays.step store request
    .ok (reply.mapError arrayError, next)
  | .inl (.inr request) => inherited (Data.Stream.step store request)
  | .inl (.inl (.inl (.inr request))) => inherited (Data.Bitmaps.step Data.Limits.default store request)
  | .inl (.inl (.inl (.inl (.inr request)))) => inherited (Data.Keyspace.step store request)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl request)))))))) =>
    inherited (Data.Lists.step Data.Limits.default store request)
  | _ => .error "fixture selected a handler outside the deterministic sample"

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

private def rejectionVectors : List (List Bytes × ArrayArgv.Error × String) :=
  [⟨argv "ARSET" missing ["0"], .wrongArity .arset, "ARSET missing 0"⟩,
   ⟨argv "ARMSET" missing ["0", "v", "1"], .wrongArity .armset, "ARMSET missing 0 v 1"⟩,
   ⟨argv "ARDELRANGE" missing ["0", "1", "2"], .wrongArity .ardelrange, "ARDELRANGE missing 0 1 2"⟩,
   ⟨argv "ARLEN" missing ["extra"], .wrongArity .arlen, "ARLEN missing extra"⟩,
   ⟨argv "ARGET" missing [""], .indexSyntax, "empty index"⟩,
   ⟨argv "ARGET" missing ["+1"], .indexSyntax, "plus sign"⟩,
   ⟨argv "ARGET" missing ["01"], .indexSyntax, "leading zero"⟩,
   ⟨argv "ARGET" missing ["-0"], .indexSyntax, "negative zero"⟩,
   ⟨argv "ARGET" missing [" 1"], .indexSyntax, "leading whitespace"⟩,
   ⟨argv "ARGET" missing ["1 "], .indexSyntax, "trailing whitespace"⟩,
   ⟨argv "ARGET" missing ["1234567890123456789012"], .indexSyntax, "overlong index"⟩,
   ⟨[ascii "ARGET", missing, [0x31, 0, 0x32]], .indexSyntax, "NUL-suffixed index"⟩,
   ⟨argv "ARGETRANGE" missing ["-", "+"], .indexSyntax, "range sentinels"⟩]

private def queueSlots : List Slot :=
  commands.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def fixture (inline : Bool) : Except String Json := do
  let frames := commands.map (frame inline)
  let body := frames.flatten
  let multi := frame inline [ascii "mUlTi"]
  let exec := frame inline [ascii "eXeC"]
  let multiSlot : Slot := ⟨5, 0, 1⟩
  let execSlot : Slot := ⟨9, 2 + 2 * commands.length, 3 + 2 * commands.length⟩
  let some plain := WireHistory.Arrays.decodeLog 0 body queueSlots
    | throw "unbatched fixture rejected"
  let log : WireExec.ClientLog :=
    ⟨0, multi ++ body ++ exec, .transaction [] multiSlot queueSlots execSlot []⟩
  let some ⟨[], some batch, []⟩ := WireExec.Arrays.decodeClient log
    | throw "clean EXEC fixture rejected"
  unless batch.queued.map Invocation.id == queueSlots.map Slot.id &&
      plain.map Invocation.id == queueSlots.map Slot.id &&
      batch.fifo == plain.map Invocation.command && (batch.call 0).id == execSlot.id do
    throw "incorrect occurrence IDs or queued requests"
  let mut store := Data.Store.empty
  let mut steps := #[]
  for (bytes, call) in frames.zip plain do
    let (reply, next) ← sampleStep store call.command
    store := next
    steps := steps.push (Json.mkObj [("bytes", octets bytes),
      ("reply", ← responseJson call.command reply), ("store", ← snapshot store)])
  let rejects ← rejectionVectors.mapM fun (args, reason, label) => do
    let bytes := frame inline args
    match WireHistory.Arrays.decodeFrame (bytes ++ exec) with
    | .ok (.error (.inr actual), rest) =>
      unless actual == reason && rest == exec do throw s!"incorrect rejection of {label}"
    | _ => throw s!"unexpected admission of {label}"
    let rejectLog : WireExec.ClientLog :=
      ⟨0, multi ++ bytes ++ exec, .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨9, 4, 5⟩ []⟩
    unless (WireExec.Arrays.decodeClient rejectLog).isNone do throw s!"EXEC admitted {label}"
    return Json.mkObj [("label", .str label), ("bytes", octets bytes)]
  for name in ["ARSCAN", "ARGREP", "ARINFO", "AROP", "ARINSERT", "ARNEXT", "ARSEEK", "ARRING", "ARLASTITEMS"] do
    unless (WireHistory.Arrays.decode (argv name missing)).toOption.isNone do
      throw s!"unexpected admission of {name}"
  return Json.mkObj [("encoding", .str (if inline then "inline" else "multibulk")),
    ("steps", toJson steps), ("multi", octets multi), ("exec", octets exec),
    ("rejections", toJson rejects)]

public def main : IO Unit := do
  for inline in [false, true] do
    match fixture inline with
    | .ok json => IO.println json.compress
    | .error reason => throw (IO.userError reason)
