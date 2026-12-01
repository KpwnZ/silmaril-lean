module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.SortedCount.Checks
meta import Silmaril.Servers.Redis.WireExec.SortedCount.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis
open Data.SortedSets (Entry SortedSet)
open ListArgv (ascii)
open WireExec.SortedCount (probeControls probeOperations probeStores)
open WireHistory.SortedCount (Response response)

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

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error (.inl (.inherited (.inherited .wrongType))) =>
    .ok (Json.mkObj [("error", .str "WRONGTYPE Operation against a key holding the wrong kind of value")])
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
private def missing := ascii "ghost"
private def wrong := ascii "wrong"
private def binary : Bytes := [13, 0, 255, 10]

-- Seed exact score bits independently of the endpoint decoder.
private def entries : List Entry :=
  [⟨ascii "negInf", ⟨0xfff0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negOuter", ⟨0xc340000000000001, by decide, by decide⟩⟩,
   ⟨ascii "negEdge", ⟨0xc340000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negInner", ⟨0xc33fffffffffffff, by decide, by decide⟩⟩,
   ⟨ascii "negOne", ⟨0xbff0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negSub", ⟨0x8000000000000001, by decide, by decide⟩⟩,
   ⟨ascii "negZero", ⟨0, by decide, by decide⟩⟩,
   ⟨[], ⟨0, by decide, by decide⟩⟩,
   ⟨ascii "posSub", ⟨0x0000000000000001, by decide, by decide⟩⟩,
   ⟨binary, ⟨0x3fe0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "posOne", ⟨0x3ff0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "posInner", ⟨0x433fffffffffffff, by decide, by decide⟩⟩,
   ⟨ascii "posEdge", ⟨0x4340000000000000, by decide, by decide⟩⟩,
   ⟨ascii "posOuter", ⟨0x4340000000000001, by decide, by decide⟩⟩,
   ⟨ascii "posInf", ⟨0x7ff0000000000000, by decide, by decide⟩⟩]

private def seeded : SortedSet := ⟨entries, by decide, by decide⟩

-- 100 zero ties span the pinned B+ tree's 96-entry leaf capacity.
private def wideEntries : List Entry :=
  entries ++ (List.range 100).map (fun i =>
    ⟨[0x74, UInt8.ofNat i], ⟨0, by decide, by decide⟩⟩)

private def wide : SortedSet := ⟨wideEntries, by decide, by decide⟩
private def store : Data.Store :=
  ((Data.Store.empty.setString wrong [0, 255]).write key (some (.sortedSet seeded))).write []
    (some (.sortedSet wide))

private def zcount := ascii "zCoUnT"

private structure Endpoint where
  word : String
  bound : Data.SortedSets.ScoreBound

private def opened (endpoint : Endpoint) : Endpoint :=
  ⟨"(" ++ endpoint.word, { endpoint.bound with exclusive := true }⟩

private def commands : List (List Bytes × Data.SortedSets.Command) :=
  let negInf : Endpoint := ⟨"-inf", ⟨⟨0xfff0000000000000, by decide, by decide⟩, false⟩⟩
  let negEdge : Endpoint := ⟨"-9007199254740992", ⟨⟨0xc340000000000000, by decide, by decide⟩, false⟩⟩
  let negInner : Endpoint := ⟨"-9007199254740991", ⟨⟨0xc33fffffffffffff, by decide, by decide⟩, false⟩⟩
  let negOne : Endpoint := ⟨"-1", ⟨⟨0xbff0000000000000, by decide, by decide⟩, false⟩⟩
  let zero : Endpoint := ⟨"0", ⟨⟨0, by decide, by decide⟩, false⟩⟩
  let posOne : Endpoint := ⟨"1", ⟨⟨0x3ff0000000000000, by decide, by decide⟩, false⟩⟩
  let posInner : Endpoint := ⟨"9007199254740991", ⟨⟨0x433fffffffffffff, by decide, by decide⟩, false⟩⟩
  let posEdge : Endpoint := ⟨"9007199254740992", ⟨⟨0x4340000000000000, by decide, by decide⟩, false⟩⟩
  let posInf : Endpoint := ⟨"+inf", ⟨⟨0x7ff0000000000000, by decide, by decide⟩, false⟩⟩
  let count := fun (k : Key) (lo hi : Endpoint) =>
    ([zcount, k, ascii lo.word, ascii hi.word], Data.SortedSets.Command.zcount k lo.bound hi.bound)
  [(negInf, posInf), (opened negInf, posInf), (negInf, opened posInf), (opened negInf, opened posInf),
    (negInf, negInf), (negInf, opened negInf), (opened negInf, negInf),
    (posInf, posInf), (opened posInf, posInf), (posInf, opened posInf), (posInf, negInf),
    (negEdge, posEdge), (opened negEdge, opened posEdge), (negEdge, negEdge), (posEdge, posEdge),
    (negEdge, opened negInner), (opened posInner, posEdge), (posEdge, negEdge),
    (zero, zero), (opened zero, zero), (zero, opened zero), (opened zero, opened zero),
    (negOne, posOne), (opened negOne, opened posOne), (negOne, opened zero), (opened zero, posOne), (opened posOne, opened posInner)].map
      (fun (lo, hi) => count key lo hi) ++
    [count [] zero zero, count [] (opened zero) posOne, count missing negInf posInf,
      count wrong negInf posInf, count wrong posEdge negEdge]

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def quoted (word : Bytes) : Bytes :=
  let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
  [0x22] ++ word.flatMap (fun b => [0x5c, 0x78, hex (b / 16), hex (b % 16)]) ++ [0x22]

private def frame (inline : Bool) (argv : List Bytes) : Bytes :=
  if inline then List.intercalate [0x20] (argv.map quoted) ++ line ""
  else line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private def config : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩

private def rejected : List (String × List Bytes × SortedSetArgv.Count.Error) :=
  let lower := fun label word => (label, [zcount, key, word, ascii "0"], .unsupportedEndpoint .lower)
  let lowerInf := fun label word => (label, [zcount, key, word, ascii "+inf"], .unsupportedEndpoint .lower)
  [("keyless", [zcount], .wrongArity), ("short", [zcount, key, ascii "0"], .wrongArity),
   ("extra", [zcount, key, ascii "0", ascii "0", []], .wrongArity),
   lower "empty" [], lower "bare-open" (ascii "("), lower "double-open" (ascii "((0"),
   lower "neg-zero" (ascii "-0"), lower "open-neg-zero" (ascii "(-0"),
   lower "plus-zero" (ascii "+0"), lower "leading-zero" (ascii "00"), lower "decimal" (ascii "0.0"),
   lower "exponent" (ascii "0e2"), lower "hex" (ascii "0x0p+0"),
   lower "leading-space" (ascii " 0"), lower "trailing-space" (ascii "0 "),
   lower "nul-suffix" [0x30, 0, 255], lower "nul-prefix" [0, 255], lower "nonascii" [255],
   lower "underflow" (ascii "-1e-9999"), lowerInf "overflow" (ascii "1e9999"),
   lowerInf "bare-inf" (ascii "inf"), lowerInf "caps-inf" (ascii "+INF"), lowerInf "long-inf" (ascii "+infinity"),
   lowerInf "wide-exact" (ascii "9007199254740994"),
   ("positive-round", [zcount, key, ascii "9007199254740993", ascii "9007199254740992"], .unsupportedEndpoint .lower),
   ("negative-round", [zcount, key, ascii "-9007199254740993", ascii "-9007199254740992"], .unsupportedEndpoint .lower),
   lower "nan" (ascii "NaN"), lower "nan-payload" (ascii "(nan(a)"),
   ("wrongtype-malformed", [zcount, wrong, ascii "0", ascii "x"], .unsupportedEndpoint .upper),
   ("missing-malformed", [zcount, missing, ascii "0", ascii "x"], .unsupportedEndpoint .upper),
   ("both-malformed", [zcount, key, ascii "x", ascii "y"], .unsupportedEndpoint .lower)]

private def boundaries (inline : Bool) : Except String Json := do
  let frames := commands.map (frame inline ∘ Prod.fst)
  let expected := commands.map (WireHistory.SortedCount.ofSortedSet ∘ Prod.snd)
  let slots := frames.mapIdx fun i _ => (⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩ : WireHistory.Slot)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let log : WireExec.ClientLog := ⟨0, multi ++ body ++ exec,
    .transaction [] ⟨5, 0, 1⟩ slots ⟨9, 2 + 2 * slots.length, 3 + 2 * slots.length⟩ []⟩
  let some plain := WireHistory.SortedCount.decodeLog config 0 body slots
    | throw "unbatched boundary corpus rejected"
  let some ⟨[], some batch, []⟩ := WireExec.SortedCount.decodeClient config log
    | throw "clean EXEC boundary corpus rejected"
  let metadata := fun (call : Invocation WireHistory.SortedCount.Request) =>
    (call.id, call.invoked, call.returned)
  let expectedSlots := slots.map fun slot => (slot.id, slot.invoked, slot.returned)
  unless plain.map Invocation.command == expected && batch.fifo == expected &&
      plain.map metadata == expectedSlots && batch.queued.map metadata == expectedSlots do
    throw "boundary corpus dispatch or FIFO mismatch"
  let snapshot := fun (s : Data.Store) => storeJson ([key, [], wrong, missing].map fun k => (k, s k))
  let initial ← snapshot store
  let replies ← commands.mapM fun (_, command) => do
    let (result, next) := Data.SortedSets.step store command
    unless (← snapshot next) == initial do throw "a ZCOUNT changed the fixture store"
    responseJson (response result)
  let suffix := frames.headD []
  let bad ← rejected.mapM fun (name, argv, want) => do
    let bytes := frame inline argv
    match WireHistory.SortedCount.decodeFrame config (bytes ++ suffix) with
    | .ok (.error (.inr reason), rest) =>
      unless rest == suffix && reason == want do throw s!"incorrect rejection or suffix in {name}"
      return (name, octets bytes)
    | _ => throw s!"unexpected admission or framing failure in {name}"
  return Json.mkObj [("encoding", .str (if inline then "inline" else "RESP2")),
    ("multi", octets multi), ("exec", octets exec), ("frames", toJson (frames.map octets)),
    ("replies", toJson replies), ("store", initial),
    ("rejected", Json.mkObj bad)]

private def fixture : Except String Json := do
  return Json.mkObj [("mixed", toJson [← mixed false, ← mixed true]),
    ("boundaries", toJson [← boundaries true, ← boundaries false])]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
