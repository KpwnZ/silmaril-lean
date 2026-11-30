module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Arrays.Thms
meta import Silmaril.Servers.Redis.WireExec.Arrays.Defs

open Lean (Json toJson)
open Silmaril.Servers Silmaril.Servers.Redis
open ListArgv (ascii)
open WireHistory (Slot)
open Data.Hash (Field Projection)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)

private def bindings (fields : List Field) : Json :=
  toJson (fields.map fun (field, value) => [octets field, octets value])

private def replyJson : Data.Reply → Except String Json
  | .null => .ok .null
  | .ok => .ok (.str "OK")
  | .integer n => .ok (toJson n)
  | .bulk value => .ok (Json.mkObj [("bulk", octets value)])
  | .array items => do return toJson (← items.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def errorJson (reason : Data.Error) : Except String Json := do
  let message ← match reason with
    | .wrongType => .ok "WRONGTYPE Operation against a key holding the wrong kind of value"
    | .invalidInteger => .ok "ERR value is not an integer or out of range"
    | .hashValueNotInteger => .ok "ERR hash value is not an integer"
    | .incrementOverflow => .ok "ERR increment or decrement would overflow"
    | .integerOutOfRange => .ok "ERR value is out of range"
    | .signedMagnitudeOutOfRange =>
      .ok "ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807"
    | _ => .error s!"unexpected fixture error {repr reason}"
  return Json.mkObj [("exact", Json.mkObj [("error", .str message)])]

private def viewJson : Projection → Json
  | .fields => .str "fields"
  | .values => .str "values"
  | .pairs => .str "pairs"

private def specJson : HashArgv.Response → Except String Json
  | .error reason => errorJson reason
  | .ok (.exact reply) => do return Json.mkObj [("exact", ← replyJson reply)]
  | .ok (.randomField entries) =>
    .ok (Json.mkObj [("randomField", bindings entries)])
  | .ok (.sample entries count replacement view) => .ok (Json.mkObj [
    ("sample", bindings entries), ("count", toJson count), ("replacement", toJson replacement),
    ("view", viewJson view)])
  | .ok (.permutation entries view) =>
    .ok (Json.mkObj [("permutation", bindings entries), ("view", viewJson view)])

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.hash hash) => .ok (Json.mkObj [("hash", bindings hash.entries)])
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some (.memberSet set) => .ok (Json.mkObj [("set", toJson (set.members.map octets))])
  | some (.array array) =>
    .ok (Json.mkObj [("array", toJson (array.entries.map fun (i, v) => [toJson i, octets v]))])
  | some value => .error s!"unexpected fixture value {repr value}"

private def hash : Key := [0, 255]
private def missing : Key := ascii "missing"
private def wrong : Key := ascii "wrong"
private def array : Key := ascii "array"
private def queue : Key := ascii "queue"
private def members : Key := ascii "set"

private def snapshot (store : Data.Store) : Except String Json := do
  return toJson (← [hash, missing, wrong, array, queue, members, []].mapM fun key => do
    return [octets key, ← valueJson (store key)])

private def argv (cmd : String) (key : Key) (args : List String := []) : List Bytes :=
  ascii cmd :: key :: args.map ascii

private def signedMin := "-9223372036854775808"
private def signedMax := "9223372036854775807"
private def pairMax := "4611686018427387903"
private def pairOverflow := "4611686018427387904"

private def commands : List (List Bytes) :=
  [argv "hGeTeX" hash ["fIeLdS", "3", "a", "a", ""],
   argv "HRANDFIELD" hash,
   argv "HRANDFIELD" hash ["-3", "WITHVALUES"],
   argv "HRANDFIELD" missing ["-" ++ signedMax],
   argv "HRANDFIELD" missing ["-" ++ pairMax, "WITHVALUES"],
   argv "HINCRBY" hash ["n", signedMin],
   argv "HINCRBY" hash ["n", "-1"],
   argv "HINCRBY" hash ["n", signedMax],
   argv "HINCRBY" hash ["n", "1"],
   argv "HINCRBY" hash ["n", signedMax],
   argv "HINCRBY" hash ["n", "1"],
   argv "HINCRBY" [] ["n", "0"],
   argv "HRANDFIELD" [] ["-3", "WithValues"],
   [ascii "HSET", hash, ascii "a", ascii "same", ascii "b", ascii "same",
    [], [], [0, 255], [255, 0], ascii "FIELDS", ascii "marker", ascii "bad", ascii "01"],
   argv "HINCRBY" hash ["bad", "0"],
   [ascii "HGETEX", hash, ascii "fIeLdS" ++ [0, 255], ascii "5", [], [0, 255],
    ascii "FIELDS", ascii "a", ascii "a"],
   argv "HGETEX" hash ["FIELDS", "2", "missing", ""],
   argv "HGETEX" hash ["FIELDS", "2", "PERSIST", "WITHVALUES"],
   argv "HGETALL" hash,
   argv "hrandField" hash,
   argv "HRANDFIELD" hash ["0"],
   argv "HRANDFIELD" hash ["0", "WITHVALUES"],
   argv "HRANDFIELD" hash ["1"],
   argv "HRANDFIELD" hash ["3"],
   argv "HRANDFIELD" hash [signedMax],
   argv "HRANDFIELD" hash ["-3"],
   argv "HRANDFIELD" hash ["2", "wItHvAlUeS"],
   argv "HRANDFIELD" hash [pairMax, "WITHVALUES"],
   argv "HRANDFIELD" hash ["-12", "WITHVALUES"],
   [ascii "HRANDFIELD", hash, ascii "2", ascii "withvalues" ++ [0, 255]],
   argv "SET" wrong ["string"],
   argv "HGETEX" wrong ["FIELDS", "1", "a"],
   argv "HINCRBY" wrong ["a", "1"],
   argv "HRANDFIELD" wrong,
   argv "HRANDFIELD" wrong ["0"],
   argv "HRANDFIELD" wrong ["0", "WITHVALUES"],
   argv "HRANDFIELD" wrong [signedMin],
   argv "HRANDFIELD" wrong [signedMin, "WITHVALUES"],
   argv "HRANDFIELD" wrong [pairOverflow, "WITHVALUES"],
   argv "HRANDFIELD" wrong ["-" ++ pairOverflow, "WITHVALUES"],
   argv "HRANDFIELD" wrong ["WITHVALUES"],
   argv "HRANDFIELD" missing ["9223372036854775808"],
   argv "HINCRBY" wrong ["a", "-9223372036854775809"],
   argv "HINCRBY" missing ["a", "9223372036854775808"],
   argv "ARSET" array ["2", "cell"],
   argv "ARGET" array ["2"],
   argv "HRANDFIELD" array ["1", "WITHVALUES"],
   argv "RPUSH" queue ["front", "back"],
   argv "LRANGE" queue ["0", "-1"],
   argv "HINCRBY" queue ["a", "1"],
   argv "SADD" members ["a", "b"],
   argv "HGETEX" members ["FIELDS", "1", "a"],
   argv "HGETDEL" hash ["FIELDS", "2", "a", "a"],
   argv "HGETEX" hash ["FIELDS", "2", "a", "b"]] ++
  (["", "+1", "01", "-0", "-", " 1", "1 ", "1\x002", "9".pushn '9' 20]).flatMap fun token =>
    [argv "HINCRBY" wrong ["a", token], argv "HRANDFIELD" wrong [token, "WITHVALUES"]]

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

private def rejectionVectors : List (String × List Bytes) :=
  [("short HINCRBY", argv "HINCRBY" wrong ["a"]),
   ("long HINCRBY", argv "HINCRBY" wrong ["a", "1", "extra"]),
   ("short HGETEX", argv "HGETEX" wrong ["FIELDS", "0"]),
   ("short HRANDFIELD", [ascii "HRANDFIELD"]),
   ("absent zero field count", argv "HGETEX" missing ["FIELDS", "0", "a"]),
   ("wrong type before field count", argv "HGETEX" wrong ["FIELDS", "0", "a"]),
   ("negative field count", argv "HGETEX" missing ["FIELDS", "-1", "a"]),
   ("leading plus field count", argv "HGETEX" missing ["FIELDS", "+1", "a"]),
   ("leading zero field count", argv "HGETEX" missing ["FIELDS", "01", "a"]),
   ("NUL in field count", argv "HGETEX" missing ["FIELDS", "1\x002", "a"]),
   ("largest field count", argv "HGETEX" missing ["FIELDS", "2147483647", "a"]),
   ("field count overflow", argv "HGETEX" missing ["FIELDS", "2147483648", "a"]),
   ("short field block", argv "HGETEX" missing ["FIELDS", "2", "a"]),
   ("long field block", argv "HGETEX" missing ["FIELDS", "1", "a", "b"]),
   ("duplicate field block", argv "HGETEX" missing ["FIELDS", "1", "a", "FIELDS"]),
   ("PERSIST prefix", argv "HGETEX" hash ["PERSIST", "FIELDS", "1", "a"]),
   ("PERSIST suffix", argv "HGETEX" hash ["FIELDS", "1", "a", "PERSIST"]),
   ("past deadline", argv "HGETEX" hash ["PXAT", "1", "FIELDS", "1", "a"]),
   ("wrong sample flag", argv "HRANDFIELD" wrong ["1", "WITHVALUESX"]),
   ("invalid count before flag", argv "HRANDFIELD" wrong ["+1", "WITHVALUESX"]),
   ("minimum count before flag", argv "HRANDFIELD" wrong [signedMin, "WITHVALUESX"]),
   ("extra sample flag", argv "HRANDFIELD" wrong ["1", "WITHVALUES", "extra"])]

private def fixtureStep (store : Data.Store) :
    WireHistory.Arrays.Request → Except String (HashArgv.Response × Data.Store)
  | .inl (.inl (.inl (.inl (.inl (.inl request))))) =>
    match WireHistory.stepWith Data.Limits.default store request [] with
    | some result => .ok result
    | none => .error "fixture needs a set choice"
  | .inr request =>
    match Data.Arrays.step store request with
    | (.ok reply, next) => .ok (.ok (.exact reply), next)
    | (.error reason, _) => .error s!"unexpected array error {repr reason}"
  | _ => .error "unexpected fixture command family"

private def queueSlots : List Slot :=
  commands.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def fixture (inline : Bool) : Except String Json := do
  let frames := commands.map (frame inline)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let multiSlot : Slot := ⟨5, 0, 1⟩
  let execSlot : Slot := ⟨9, 2 + 2 * commands.length, 3 + 2 * commands.length⟩
  let some plain := WireHistory.Arrays.decodeLog 0 body queueSlots
    | throw "unbatched fixture rejected"
  let tx : WireExec.ClientLog :=
    ⟨0, multi ++ body ++ exec, .transaction [] multiSlot queueSlots execSlot []⟩
  let some ⟨[], some batch, []⟩ := WireExec.Arrays.decodeClient tx
    | throw "clean EXEC fixture rejected"
  unless plain.map Invocation.id == queueSlots.map Slot.id &&
      batch.queued.map Invocation.id == queueSlots.map Slot.id &&
      batch.fifo == plain.map Invocation.command && (batch.call 0).id == execSlot.id do
    throw "incorrect occurrence IDs or FIFO requests"
  let mut store := Data.Store.empty
  let mut steps := #[]
  for (bytes, call) in frames.zip plain do
    let (spec, next) ← fixtureStep store call.command
    store := next
    steps := steps.push (Json.mkObj [("bytes", octets bytes),
      ("reply", ← specJson spec), ("store", ← snapshot store)])
  let rejects ← rejectionVectors.mapM fun (label, args) => do
    let bytes := frame inline args
    match WireHistory.Arrays.decodeFrame (bytes ++ exec) with
    | .ok (.error _, rest) =>
      unless rest == exec do throw s!"incorrect suffix for {label}"
    | .ok (.ok _, _) => throw s!"unexpected admission of {label}"
    | .error reason => throw s!"bad framing for {label}: {repr reason}"
    let rejected : WireExec.ClientLog :=
      ⟨0, multi ++ bytes ++ exec, .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨9, 4, 5⟩ []⟩
    unless (WireExec.Arrays.decodeClient rejected).isNone do throw s!"EXEC admitted {label}"
    return Json.mkObj [("label", .str label), ("bytes", octets bytes)]
  return Json.mkObj [("encoding", .str (if inline then "inline" else "multibulk")),
    ("steps", toJson steps), ("multi", octets multi), ("exec", octets exec),
    ("rejections", toJson rejects)]

public def main : IO Unit := do
  for inline in [false, true] do
    match fixture inline with
    | .ok json => IO.println json.compress
    | .error reason => throw (IO.userError reason)
