module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.PackedBitfields.Defs
meta import Silmaril.Servers.Redis.WireExec.PackedBitfields.Defs

open Lean (Json toJson)
open Silmaril.Servers Silmaril.Servers.Redis
open ListArgv (ascii)
open WireHistory (Slot)
open WireHistory.PackedBitfields (Request Response HandlerError packedError)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def replyJson : Data.Reply → Json
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .ok => .str "OK"
  | .status status => .str status
  | .integer value => toJson value
  | .bulk bytes => bulk bytes
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => replyJson item)
  | .score value => Json.mkObj [("binary64", toJson value.bits.toNat)]

private def responseJson : Response → Except String Json
  | .ok reply => .ok (replyJson reply)
  | .error reason => do
    let message ← match reason with
      | .inherited (.inherited .wrongType) =>
        pure "WRONGTYPE Operation against a key holding the wrong kind of value"
      | .inherited (.inherited .invalidInteger) => pure "ERR value is not an integer or out of range"
      | .invalidEncoding =>
        pure "ERR Invalid bitfield type. Use something like i16 u8. Note that u64 is not supported but i64 is."
      | .invalidOffset => pure "ERR bit offset is not an integer or out of range"
      | .invalidOverflow => pure "ERR Invalid OVERFLOW type specified"
      | .packedSyntax => pure "ERR syntax error"
      | .readOnly => pure "ERR BITFIELD_RO only supports the GET subcommand"
      | _ => throw s!"unexpected fixture error {repr reason}"
    return errorJson message

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some (.hash fields) =>
    .ok (Json.mkObj [("hash", toJson (fields.entries.map fun (field, value) => [octets field, octets value]))])
  | some (.array array) =>
    .ok (Json.mkObj [("array", toJson (array.entries.map fun (index, value) => [toJson index, octets value]))])
  | some value => .error s!"unexpected fixture value {repr value}"

private def k : Key := [0, 255]
private def missing := ascii "missing"
private def failed := ascii "failed"
private def wrong := ascii "wrong"
private def sparse := ascii "sparse"
private def hash := ascii "hash"
private def never := ascii "never"

private def argv (cmd : String) (key : Key) (args : List String := []) : List Bytes :=
  ascii cmd :: key :: args.map ascii

private def bf (key : Key) (args : List String) := argv "BITFIELD" key args
private def ro (key : Key) (args : List String) := argv "BITFIELD_RO" key args
private def minInt := "-9223372036854775808"
private def maxInt := "9223372036854775807"

private def commands : List (List Bytes) :=
  [bf missing [], ro missing [],
   ro missing ["OVERFLOW", "SAT", "gEt", "i64", "#1", "OVERFLOW", "FAIL", "GET", "u63", "7"],
   bf missing ["GET", "i1", "0", "OVERFLOW", "WRAP"],
   ro missing (List.replicate 64 ["OVERFLOW", "FAIL"]).flatten,
   bf failed ["OVERFLOW", "FAIL", "SET", "u1", "63", "2", "GET", "u8", "56"],
   argv "GET" failed,
   bf failed ["INCRBY", "u1", "63", "1", "GET", "u1", "63"],
   argv "SET" k ["123"],
   argv "SETBIT" k ["0", "1"],
   bf k ["SET", "i9", "7", "-12", "GET", "i9", "7", "GET", "u8", "#1"],
   argv "GETBIT" k ["7"],
   argv "BITCOUNT" k,
   bf k ["OVERFLOW", "FAIL", "SET", "u2", "7", "4", "GET", "u2", "7",
     "INCRBY", "u2", "7", "-5", "OVERFLOW", "SAT", "INCRBY", "u2", "7", "8",
     "INCRBY", "u2", "7", "-8", "OVERFLOW", "WRAP", "INCRBY", "u2", "7", "-1"],
   argv "GET" k,
   bf k ["SET", "i64", "#1", maxInt, "INCRBY", "i64", "#1", "1", "GET", "i64", "#1"],
   bf k ["OVERFLOW", "SAT", "INCRBY", "i64", "#1", "-1", "GET", "i64", "#1",
     "INCRBY", "i64", "#1", "-1", "SET", "i64", "#1", "0"],
   bf k ["OVERFLOW", "SAT", "SET", "i8", "0", minInt, "GET", "i8", "0",
     "SET", "i8", "0", "-9223372036854775680", "GET", "i8", "0",
     "SET", "u8", "#2", "-1", "GET", "u8", "#2"],
   bf k ["SET", "u63", "#4", maxInt, "INCRBY", "u63", "#4", "1",
     "OVERFLOW", "SAT", "INCRBY", "u63", "#4", minInt, "GET", "u63", "#4"],
   argv "bItFiElD_rO" k ["gEt\x00suffix", "i8\x00suffix", "0",
     "oVeRfLoW\x00suffix", "sAt\x00suffix", "GET", "u8\x00suffix", "#2"],
   bf [] ["SET", "i1", "0", "-1", "GET", "i1", "0"],
   argv "GET" [],
   bf [] (List.replicate 32 ["SET", "u1", "7", "1"]).flatten,
   argv "RPUSH" wrong ["left", "right"],
   bf wrong [],
   ro wrong ["OVERFLOW", "SAT"],
   bf wrong ["GET", "u8", "0"],
   bf wrong ["SET", "u1", "0", "1"],
   ro wrong ["SET", "u1", "0", "1"],
   ro wrong ["SET", "u1", "0", "1", "GET", "u64", "0"],
   ro wrong ["SET", "u1", "0", "01"],
   bf wrong ["SET", "U1", "-1", "+1"],
   bf wrong ["SET", "u1", "-1", "+1"],
   bf wrong ["SET", "u1", "0", "+1"],
   bf wrong ["INCRBY", "i8", "0", maxInt, "OVERFLOW", "oops"],
   bf wrong ["GET", "u1"],
   bf wrong ["SET", "u1", "0"],
   bf wrong ["INCRBY", "u1", "0"],
   bf wrong ["OVERFLOW"],
   bf wrong [""],
   ro missing ["GET", "u0", "-1"],
   ro missing ["GET", "i65", "0"],
   ro missing ["GET", "u64", "0"],
   ro missing ["GET", "i01", "0"],
   ro missing ["GET", "i64", "#144115188075855872"],
   ro missing ["GET", "u1", "9223372036854775808"],
   ro missing ["GET", "u1", "#-1"],
   ro missing ["GET", "u1", "#"],
   ro missing ["GET", "i64", "8388607", "GET", "i64", "#131071"],
   ro missing ["GET", "u4", "8388608"],
   bf missing ["SET", "u1", "80", "1", "nonsense"],
   bf missing ["SET", "u1", "80", "1", "SET", "u1", "0", "9223372036854775808"],
   bf missing ["SET", "u1", "80", "1", "INCRBY", "u1", "0", "-9223372036854775809"],
   argv "ARSET" sparse ["2", "cell"],
   argv "ARGET" sparse ["2"],
   ro sparse ["GET", "u1", "0"],
   argv "HINCRBY" hash ["field", "2"],
   ro hash ["GET", "u1", "0"],
   argv "HINCRBY" hash ["field", "-1"],
   argv "LRANGE" wrong ["0", "-1"]] ++
  (["", "+1", "01", "-0", " 1", "1 ", "1\x002", "9".pushn '9' 21].flatMap fun token =>
    [ro wrong ["GET", "u1", token], bf wrong ["INCRBY", "i1", "0", token]])

private def keys : List Key := ((commands.filterMap (·[1]?)) ++ [never]).eraseDups

private def snapshot (store : Data.Store) : Except String Json := do
  return toJson (← keys.mapM fun key => do return [octets key, ← valueJson (store key)])

private def limits : Data.Limits := ⟨1048576⟩

private def fixtureStep (store : Data.Store) : Request → Except String (Response × Data.Store)
  | .inr request =>
    let (reply, next) := Data.PackedBitfields.step limits store request
    .ok (reply.mapError packedError, next)
  | .inl (.inr request) =>
    let (reply, next) := Data.Arrays.step store request
    .ok (reply.mapError (HandlerError.inherited ∘ WireHistory.Arrays.arrayError), next)
  | .inl (.inl (.inl (.inl (.inr request)))) =>
    let (reply, next) := Data.Bitmaps.step limits store request
    .ok (reply.mapError (fun err => .inherited (.inherited err)), next)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr request)))))) =>
    let (reply, next) := Data.Strings.step store request
    .ok (reply.mapError (fun err => .inherited (.inherited err)), next)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl request)))))) =>
    match WireHistory.stepWith limits store request [] with
    | some (.ok (.exact reply), next) => .ok (.ok reply, next)
    | some (.error err, next) => .ok (.error (.inherited (.inherited err)), next)
    | _ => .error "unexpected relational fixture reply"
  | _ => .error "unexpected fixture route"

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

private def rejections : List (String × List Bytes × PackedBitfieldArgv.Error) :=
  let extra := ["GET", "u1", "0"] ++ (List.replicate 63 ["OVERFLOW", "WRAP"]).flatten
  [("short BITFIELD", [ascii "BITFIELD"], .wrongArity .bitfield),
   ("short BITFIELD_RO", [ascii "BITFIELD_RO"], .wrongArity .bitfieldRo),
   ("BITFIELD token cap", bf never extra, .tooManyTokens),
   ("BITFIELD_RO token cap", ro never extra, .tooManyTokens)]

private def queueSlots : List Slot :=
  commands.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def fixture (inline : Bool) : Except String Json := do
  let frames := commands.map (frame inline)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let multiSlot : Slot := ⟨5, 0, 1⟩
  let execSlot : Slot := ⟨9, 2 + 2 * commands.length, 3 + 2 * commands.length⟩
  let some plain := WireHistory.PackedBitfields.decodeLog 0 body queueSlots
    | throw "unbatched fixture rejected"
  let tx : WireExec.ClientLog :=
    ⟨0, multi ++ body ++ exec, .transaction [] multiSlot queueSlots execSlot []⟩
  let some ⟨[], some batch, []⟩ := WireExec.PackedBitfields.decodeClient tx
    | throw "clean EXEC fixture rejected"
  unless plain.map Invocation.id == queueSlots.map Slot.id &&
      batch.queued.map Invocation.id == queueSlots.map Slot.id &&
      batch.fifo == plain.map Invocation.command && (batch.call 0).id == execSlot.id do
    throw "incorrect occurrence IDs or FIFO requests"
  let mut store := Data.Store.empty
  let mut steps := #[]
  let mut responses := []
  for (bytes, call) in frames.zip plain do
    let (response, next) ← fixtureStep store call.command
    store := next
    responses := response :: responses
    steps := steps.push (Json.mkObj [("bytes", octets bytes), ("reply", ← responseJson response),
      ("store", ← snapshot store)])
  let recorded (items : List Response) (id : Nat) : WireExec.PackedBitfields.FrameReply :=
    if id = multiSlot.id then .multiOK else if id = execSlot.id then .exec items else .queued
  unless (WireExec.PackedBitfields.complete [tx] (recorded responses.reverse)).isSome &&
      (WireExec.PackedBitfields.complete [tx] (recorded responses.tail.reverse)).isNone do
    throw "incorrect EXEC reply arity check"
  let rejects ← rejections.mapM fun (label, args, expected) => do
    let bytes := frame inline args
    match WireHistory.PackedBitfields.decodeFrame (bytes ++ exec) with
    | .ok (.error (.inr reason), rest) =>
      unless reason == expected && rest == exec do throw s!"wrong rejection for {label}"
    | _ => throw s!"unexpected frame outcome for {label}"
    let rejected : WireExec.ClientLog :=
      ⟨0, multi ++ bytes ++ exec, .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨9, 4, 5⟩ []⟩
    unless (WireExec.PackedBitfields.decodeClient rejected).isNone do
      throw s!"EXEC admitted {label}"
    return Json.mkObj [("label", .str label), ("bytes", octets bytes)]
  return Json.mkObj [("encoding", .str (if inline then "inline" else "multibulk")),
    ("steps", toJson steps), ("multi", octets multi), ("exec", octets exec),
    ("keys", toJson (keys.map octets)), ("rejections", toJson rejects)]

public def main : IO Unit := do
  for inline in [false, true] do
    match fixture inline with
    | .ok json => IO.println json.compress
    | .error reason => throw (IO.userError reason)
