module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.SortedAdd.Checks
meta import Silmaril.Servers.Redis.WireExec.SortedAdd.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis
open Data.SortedSets (AddOptions Entry SortedSet)
open ListArgv (ascii)
open WireExec.SortedAdd (probeControls probeOperations probeStores)
open WireHistory.SortedAdd (Response response)

set_option maxRecDepth 6000

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def scoreJson (value : Data.SortedSets.Score) : Json :=
  Json.mkObj [("binary64", toJson value.bits.toNat)]

private def replyJson : Data.Reply → Except String Json
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | .score score => .ok (scoreJson score)
  | .array items => do return toJson (← items.attach.mapM fun ⟨item, _⟩ => replyJson item)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def errorJson (message : String) : Except String Json := .ok (Json.mkObj [("error", .str message)])

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error (.inl (.inherited (.inherited .wrongType))) =>
    errorJson "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .error (.inl (.inherited (.inherited .zaddNXAndXX))) =>
    errorJson "ERR XX and NX options at the same time are not compatible"
  | .error (.inl (.inherited (.inherited .zaddNXGTOrLT))) =>
    errorJson "ERR GT, LT, and/or NX options at the same time are not compatible"
  | .error error => .error s!"unexpected fixture error {repr error}"

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.memberSet value) => .ok (Json.mkObj [("set", toJson (value.members.map octets))])
  | some (.sortedSet value) =>
    .ok (Json.mkObj [("sortedSet", toJson (value.entries.map fun entry => [bulk entry.member, scoreJson entry.score]))])
  | some _ => .error "unexpected fixture value type"

private def storeJson (rows : List (Key × Option Data.Value)) : Except String Json := do
  return toJson (← rows.mapM fun (key, value) => do return [octets key, ← valueJson value])

private def mixed (chooseB : Bool) : Except String Json := do
  let (multi, exec) := probeControls
  let (frames, replies) := (probeOperations chooseB).unzip
  return Json.mkObj [("multi", octets multi), ("exec", octets exec), ("frames", toJson (frames.map octets)),
    ("replies", toJson (← replies.mapM responseJson)), ("stores", toJson (← (probeStores chooseB).mapM storeJson))]

private def key : Key := [0, 255, 13, 10]
private def wrong := ascii "wrong"
private def missing := ascii "missing"
private def outset := ascii "outside"
private def member := ascii "m"
private def binary : Bytes := [13, 0, 255, 10]

structure Integer where
  word : String
  bits : UInt64

private def negEdge : Integer := ⟨"-9007199254740992", 0xc340000000000000⟩
private def negInner : Integer := ⟨"-9007199254740991", 0xc33fffffffffffff⟩
private def negOne : Integer := ⟨"-1", 0xbff0000000000000⟩
private def zero : Integer := ⟨"0", 0⟩
private def one : Integer := ⟨"1", 0x3ff0000000000000⟩
private def two : Integer := ⟨"2", 0x4000000000000000⟩
private def posInner : Integer := ⟨"9007199254740991", 0x433fffffffffffff⟩
private def posEdge : Integer := ⟨"9007199254740992", 0x4340000000000000⟩

-- Typed setup uses independent binary64 literals, including prior scores
-- outside the restricted writer's lexical and numerical domain.
private def entries : List Entry :=
  [⟨ascii "negInf", ⟨0xfff0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negOuter", ⟨0xc340000000000001, by decide, by decide⟩⟩,
   ⟨ascii "negEdge", ⟨negEdge.bits, by decide, by decide⟩⟩,
   ⟨ascii "negHalf", ⟨0xbfe0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negSub", ⟨0x8000000000000001, by decide, by decide⟩⟩,
   ⟨ascii "negZero", ⟨0, by decide, by decide⟩⟩,
   ⟨ascii "posSub", ⟨0x0000000000000001, by decide, by decide⟩⟩,
   ⟨binary, ⟨0x3fe0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "posEdge", ⟨posEdge.bits, by decide, by decide⟩⟩,
   ⟨ascii "posOuter", ⟨0x4340000000000001, by decide, by decide⟩⟩,
   ⟨ascii "posInf", ⟨0x7ff0000000000000, by decide, by decide⟩⟩]

private def seeded : SortedSet := ⟨entries, by decide, by decide⟩

private def initial : Data.Store :=
  (Data.Store.empty.setString wrong [0, 255]).write key (some (.sortedSet seeded))

private abbrev Case := List Bytes × Data.SortedSets.Command
private def zadd := ascii "zAdD"

private def put (key : Key) (flags : List String) (options : AddOptions)
    (first : Integer × Bytes) (more : List (Integer × Bytes) := []) : Case :=
  (zadd :: key :: flags.map ascii ++ (first :: more).flatMap (fun (i, m) => [ascii i.word, m]),
    .zadd key options (first.1.bits, first.2) (more.map fun (i, m) => (i.bits, m)))

private def onKey (flags : List String) (options : AddOptions)
    (first : Integer × Bytes) (more : List (Integer × Bytes) := []) : Case :=
  put key flags options first more

private def commands : List Case :=
  [put missing ["XX", "LT"] { xx := true, lt := true } (zero, member),
   put missing ["CH", "Nx", "nx", "ch"] { nx := true, ch := true } (zero, member)
     [(one, member), (negEdge, [])],
   put missing ["XX", "gT", "CH"] { xx := true, gt := true, ch := true } (one, member)
     [(zero, member), (two, member), (two, member), (one, ascii "unknown")],
   ([ascii "ZSCORE", missing, member], .zscore missing member),
   put [] ["LT"] { lt := true } (posEdge, ascii "NX") [(negEdge, [])],
   put [] ["CH"] { ch := true } (posInner, ascii "NX") [(posEdge, ascii "NX"), (posEdge, ascii "NX")],
   onKey [] {} (negInner, ascii "negative") [(posInner, ascii "positive"), (posEdge, ascii "positive")],
   onKey ["cH"] { ch := true } (zero, ascii "negZero"),
   onKey ["CH", "GT"] { ch := true, gt := true } (zero, ascii "negZero") [(zero, ascii "negSub")],
   onKey ["lT", "LT", "CH", "XX"] { lt := true, ch := true, xx := true }
     (zero, ascii "negZero") [(zero, ascii "posSub"), (zero, binary), (zero, ascii "negHalf")],
   onKey ["GT", "CH"] { gt := true, ch := true } (zero, ascii "negHalf")
     [(posEdge, ascii "posInf"), (negEdge, ascii "negInf"), (two, [])],
   onKey ["LT", "CH"] { lt := true, ch := true } (posEdge, ascii "posInf")
     [(negEdge, ascii "negInf"), (negOne, ascii "LT")],
   onKey ["XX", "GT", "CH"] { xx := true, gt := true, ch := true } (negEdge, ascii "negOuter")
     [(negInner, ascii "negEdge"), (posEdge, ascii "posEdge"), (posEdge, ascii "posOuter")],
   onKey ["LT", "XX", "CH"] { xx := true, lt := true, ch := true } (posEdge, ascii "posOuter")
     [(negEdge, ascii "negEdge"), (negEdge, ascii "negOuter"), (posInner, ascii "posEdge")],
   onKey ["NX"] { nx := true } (negOne, ascii "NX") [(zero, ascii "XX"), (posEdge, [])],
   onKey [] {} (posEdge, binary) [(negEdge, binary), (zero, binary)],
   onKey ["CH"] { ch := true } (one, binary) [(zero, binary), (zero, binary)],
   put wrong ["XX"] { xx := true } (zero, member),
   put wrong ["GT", "XX", "NX", "LT"] { gt := true, xx := true, nx := true, lt := true } (zero, member),
   put wrong ["LT", "NX"] { lt := true, nx := true } (zero, member),
   onKey ["GT", "NX"] { gt := true, nx := true } (zero, member),
   onKey ["LT", "GT"] { lt := true, gt := true } (zero, member) [(one, binary)],
   ([ascii "ZMSCORE", key, binary, ascii "posInf", ascii "negInf", binary, member],
     .zmscore key binary [ascii "posInf", ascii "negInf", binary, member]),
   ([ascii "ZCOUNT", key, ascii negEdge.word, ascii posEdge.word],
     .zcount key ⟨⟨negEdge.bits, by decide, by decide⟩, false⟩
                 ⟨⟨posEdge.bits, by decide, by decide⟩, false⟩)]

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def quoted (word : Bytes) : Bytes :=
  let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
  [0x22] ++ word.flatMap (fun b => [0x5c, 0x78, hex (b / 16), hex (b % 16)]) ++ [0x22]

private def frame (inline : Bool) (argv : List Bytes) : Bytes :=
  if inline then List.intercalate [0x20] (argv.map quoted) ++ line ""
  else line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private def config : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩

private def rejected : List (String × List Bytes × SortedSetArgv.Add.Error) :=
  let score := fun label word => (label, [zadd, outset, word, member], .unsupportedScore 0)
  [("keyless", [zadd], .wrongArity),
   ("short", [zadd, outset, ascii "0"], .wrongArity),
   ("options-only", [zadd, outset, ascii "CH", ascii "NX"], .syntax),
   ("odd-conflict", [zadd, wrong, ascii "NX", ascii "XX", ascii "0"], .syntax),
   ("unknown", [zadd, outset, ascii "wat", member], .unsupportedScore 0),
   ("c-string-option", [zadd, outset, ascii "Nx" ++ [0, 255], ascii "0", member], .syntax),
   score "empty" [], score "open" (ascii "(0"), score "neg-zero" (ascii "-0"),
   score "plus-zero" (ascii "+0"), score "leading-zero" (ascii "00"),
   score "decimal" (ascii "0.5"), score "exponent" (ascii "1e2"), score "hex" (ascii "0x1p2"),
   score "leading-space" (ascii " 0"), score "trailing-space" (ascii "0 "),
   score "nul-suffix" [0x30, 0, 255], score "nonascii" [255],
   score "underflow" (ascii "-1e-9999"), score "overflow" (ascii "1e9999"),
   score "neg-inf" (ascii "-inf"), score "pos-inf" (ascii "+inf"), score "nan" (ascii "NaN"),
   score "nan-payload" (ascii "nan(a)"), score "wide-exact" (ascii "9007199254740994"),
   score "positive-round" (ascii "9007199254740993"), score "negative-round" (ascii "-9007199254740993"),
   ("incr", [zadd, outset, ascii "INCR", ascii "1", member], .unsupportedIncr),
   ("incr-xx", [zadd, outset, ascii "INCR", ascii "XX", ascii "1", member], .unsupportedIncr),
   ("incr-arity", [zadd, wrong, ascii "INCR", ascii "x", member, ascii "y", []], .unsupportedIncr),
   ("incr-round", [zadd, outset, ascii "INCR", ascii "1", member], .unsupportedIncr),
   ("incr-nan", [zadd, outset, ascii "INCR", ascii "-inf", member], .unsupportedIncr),
   ("conflict-invalid", [zadd, wrong, ascii "NX", ascii "XX", ascii "GT", ascii "x", member],
     .unsupportedScore 0),
   ("gt-conflict-incr", [zadd, wrong, ascii "GT", ascii "LT", ascii "INCR", ascii "x", member, ascii "y", []],
     .unsupportedIncr),
   ("late-existing", [zadd, key, ascii "1", ascii "negInf", ascii "NaN", member], .unsupportedScore 1),
   ("late-after-writer", [zadd, missing, ascii "1", member, ascii "NaN", []], .unsupportedScore 1),
   ("late-missing", [zadd, outset, ascii "0", member, ascii "XX", []], .unsupportedScore 1),
   ("late-wrong", [zadd, wrong, ascii "0", member, ascii "NaN", []], .unsupportedScore 1)]

private def snapshot (store : Data.Store) : Except String Json :=
  storeJson ([key, [], wrong, missing, outset].map fun k => (k, store k))

private def run : List Case → Data.Store → Except String (List Json × List Json)
  | [], store => do return ([], [← snapshot store])
  | (_, command) :: rest, store => do
    let (reply, next) := Data.SortedSets.step store command
    let (replies, stores) ← run rest next
    return ((← responseJson (response reply)) :: replies, (← snapshot store) :: stores)

private def boundaries (inline : Bool) : Except String Json := do
  let frames := commands.map (frame inline ∘ Prod.fst)
  let expected := commands.map (WireHistory.SortedAdd.ofSortedSet ∘ Prod.snd)
  let slots := frames.mapIdx fun i _ => (⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩ : WireHistory.Slot)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let log : WireExec.ClientLog := ⟨0, multi ++ body ++ exec,
    .transaction [] ⟨5, 0, 1⟩ slots ⟨9, 2 + 2 * slots.length, 3 + 2 * slots.length⟩ []⟩
  let some plain := WireHistory.SortedAdd.decodeLog config 0 body slots
    | throw "unbatched ZADD corpus rejected"
  let some ⟨[], some batch, []⟩ := WireExec.SortedAdd.decodeClient config log
    | throw "clean EXEC ZADD corpus rejected"
  let metadata := fun (call : Invocation WireHistory.SortedAdd.Request) =>
    (call.id, call.invoked, call.returned)
  let expectedSlots := slots.map fun slot => (slot.id, slot.invoked, slot.returned)
  unless plain.map Invocation.command == expected && batch.fifo == expected &&
      plain.map metadata == expectedSlots && batch.queued.map metadata == expectedSlots do
    throw "boundary corpus dispatch or FIFO mismatch"
  let (replies, stores) ← run commands initial
  let suffix := frames.headD []
  let bad ← rejected.mapM fun (name, argv, want) => do
    let bytes := frame inline argv
    match WireHistory.SortedAdd.decodeFrame config (bytes ++ suffix) with
    | .ok (.error (.inr reason), rest) =>
      unless rest == suffix && reason == want do throw s!"incorrect rejection or suffix in {name}"
      return (name, octets bytes)
    | _ => throw s!"unexpected admission or framing failure in {name}"
  return Json.mkObj [("encoding", .str (if inline then "inline" else "RESP2")),
    ("multi", octets multi), ("exec", octets exec), ("frames", toJson (frames.map octets)),
    ("replies", toJson replies), ("stores", toJson stores), ("rejected", Json.mkObj bad)]

private def fixture : Except String Json := do
  return Json.mkObj [("mixed", toJson [← mixed false, ← mixed true]),
    ("boundaries", toJson [← boundaries true, ← boundaries false])]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
