module

import Silmaril.Servers.Redis.WireHistory.Clocked.Thms
meta import Silmaril.Servers.Redis.WireHistory.Clocked.Defs

namespace Silmaril.Servers.Redis.WireHistory.Clocked

open ListArgv (ascii)
open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)

private def binary : Bytes := [0, 255, 13, 10]
private def key : Key := [255, 0]
private def limits := Limits.default

/-- Test encoder for positive RESP2 requests. -/
private def resp (argv : List Bytes) : Bytes :=
  ascii s!"*{argv.length}\r\n" ++ argv.flatMap fun arg =>
    ascii s!"${arg.length}\r\n" ++ arg ++ ascii "\r\n"

private def parseNames : List (List Bytes × Data.ClockedStore.Command) :=
  let k := ascii "k"
  let expiry := fun (setter : Lifetime.Expiry.Setter) =>
    ([setter.token, k, ascii "0", ascii "nx" ++ [0, 255]], .at k (.setExpiry setter (ascii "0")
      [ascii "nx" ++ [0, 255]]))
  let query := fun (q : Lifetime.Expiry.Query) => ([q.token, k], .at k (.query q))
  [
    expiry .expire, expiry .expireat, expiry .pexpire, expiry .pexpireat,
    query .ttl, query .pttl, query .expiretime, query .pexpiretime,
    ([ascii "PeRsIsT", k], .at k .persist),
    ([ascii "gEt", key], .at key (.value .get)),
    ([ascii "sEt", key, binary], .at key (.value (.set binary))),
    ([ascii "dEl", key, k, key], .del key [k, key]),
    ([ascii "lPuSh", key, binary, [], binary], .at key (.value (.lpush binary [[], binary]))),
    ([ascii "lPoP", key], .at key (.value .lpop)),
    ([ascii "aPpEnD", key, binary], .at key (.value (.append binary))),
    ([ascii "GeTrAnGe", key, ascii "-1", ascii "0"], .at key (.value (.getrange (-1) 0))),
    ([ascii "SuBsTr", key, ascii "-9223372036854775808", ascii "9223372036854775807"],
      .at key (.value (.getrange (-9223372036854775808) 9223372036854775807))),
    ([ascii "SeTrAnGe", key, ascii "9223372036854775808", binary],
      .at key (.value (.setrange 9223372036854775808 binary))),
    ([ascii "ZsCoRe", key, binary], .at key (.sorted (.zscore binary))),
    ([ascii "ZmScOrE", key, binary, [], binary], .at key (.sorted (.zmscore binary [[], binary]))),
    ([ascii "ZrEm", key, binary, binary], .at key (.sorted (.zrem binary [binary]))),
    ([ascii "ZcOuNt", key, ascii "(-inf", ascii "+inf"], .at key (.sorted (.zcount
      ⟨SortedSetArgv.Count.negativeInfinity, true⟩ ⟨SortedSetArgv.Count.positiveInfinity, false⟩)))
  ]

#guard parseNames.all fun (argv, command) => decide (ClockedArgv.decode limits argv = .ok command)
#guard parseNames.all fun (argv, command) =>
  decide (decodeFrame limits (resp argv ++ binary) = .ok (.ok command, binary))

#guard match ClockedArgv.decode limits (["ZCOUNT", "k", "(-9007199254740992", "9007199254740992"].map ascii) with
  | .ok (.at _ (.sorted (.zcount lower upper))) =>
    lower.exclusive && !upper.exclusive &&
    lower.score.bits == SortedSetArgv.Count.integerBits (-9007199254740992) &&
    upper.score.bits == SortedSetArgv.Count.integerBits 9007199254740992
  | _ => false

private def rejected : List (List Bytes) := [
  [], ["GET", "k", "extra"].map ascii, ["SET", "k", "v", "KEEPTTL"].map ascii,
  ["LPOP", "k", "1"].map ascii, ["DEL"].map ascii, ["LPUSH", "k"].map ascii,
  ["ZMSCORE", "k"].map ascii, ["ZREM", "k"].map ascii, ["ZCARD", "k"].map ascii,
  ["ZCOUNT", "k", "0.5", "+inf"].map ascii, ["ZCOUNT", "k", "-inf", "9007199254740993"].map ascii,
  ["ZCOUNT", "k", "-inf", "INF"].map ascii, ["PERSIST", "k", "EXTRA"].map ascii,
  ["PEXPIRE", "k"].map ascii, ["TTL", "k", "EXTRA"].map ascii,
  ["GETRANGE", "k", "-0", "1"].map ascii, ["SETRANGE", "k", "+1", "v"].map ascii,
  ["SETEX", "k", "1", "v"].map ascii, ["UNLINK", "k"].map ascii, [ascii "GET" ++ [0], key]
]

#guard rejected.all fun argv =>
  match ClockedArgv.decode limits argv with
  | .ok _ => false
  | .error _ => true

#guard decide (decodeFrame limits (ascii "SeT \"\\xff\\x00\" \"\\x00\\xff\\r\\n\"\r\n" ++ binary) =
  .ok (.ok (.at key (.value (.set binary))), binary))
#guard decide (decodeFrame limits (ascii "*0\r\n") = .error .invalid)
#guard decide (decodeFrame limits (ascii "*2147483648\r\n") = .error .invalid)
#guard decide (decodeFrame limits (ascii "*1\r\n$3\r\nGE") = .error .incomplete)
#guard decide (decodeFrame limits (ascii "GET \"unterminated\n") = .error .invalid)
#guard decide (decodeFrame limits (ascii "GET " ++ key ++ [10]) = .error .invalid)
#guard decide (decodeFrame limits (ascii " \t\n" ++ binary) =
  .ok (.error (.expiry (.lifetime (.core .missingCommand))), binary))

#guard decide (decodeFrame limits (ascii "PERSIST \"\\xff\\x00\" extra\n" ++ binary) =
  .ok (.error (.expiry (.lifetime .unsupportedExpiryForm)), binary))

-- An artificial small limit isolates inclusive argv and bulk-frame boundaries.
#guard decide (decodeFrame ⟨3⟩ (resp [ascii "GET", [0, 255, 0]]) =
  .ok (.ok (.at [0, 255, 0] (.value .get)), []))
#guard decide (decodeFrame ⟨3⟩ (resp [ascii "GET", binary]) = .error .invalid)
#guard decide (decodeFrame ⟨3⟩ (ascii "GET abcd\n") = .ok (.error .limits, []))

private def t999 : Millis := ⟨999, by decide⟩
private def t1000 : Millis := ⟨1000, by decide⟩
private def t1001 : Millis := ⟨1001, by decide⟩
private def t1100 : Millis := ⟨1100, by decide⟩
private def sampled := ascii "sampled"
private def immediate := ascii "immediate"
private def overwritten := ascii "overwritten"
private def overdue := ascii "overdue"
private def untouched := ascii "untouched"
private def listKey := ascii "list"

private def initial : Database :=
  let db := Database.ofStore t999 Data.Store.empty
  let db := [key, sampled, immediate, overwritten, overdue, untouched].foldl
    (fun db k => db.write k (some ⟨.string binary, some t1000⟩)) db
  db.write listKey (some ⟨.list binary [], some t1100⟩)

private def clients : List ClientLog := [
  ⟨1, resp [ascii "APPEND", key, [7]] ++ ascii "PTTL \"\\xff\\x00\"\r\n" ++
    resp [ascii "GET", key] ++ resp [ascii "GET", key] ++
    resp [ascii "DEL", overdue, listKey, listKey, overdue],
    [⟨40, 0, 20⟩, ⟨42, 1, 21⟩, ⟨71, 2, 22⟩, ⟨19, 3, 23⟩, ⟨11, 4, 24⟩]⟩,
  ⟨2, ascii "GET list\nPEXPIRE immediate 0 XX\n" ++ resp [ascii "SET", overwritten, binary],
    [⟨5, 5, 25⟩, ⟨8, 6, 26⟩, ⟨9, 7, 27⟩]⟩
]

private def schedule : Schedule := [
  .call 0, .call 4, .advance t1000, .call 0, .sample sampled, .call 0,
  .call 2, .call 2, .advance t1001, .call 0, .call 0
]

private def ids (observations : List Observation) : List (Option Nat) :=
  observations.map fun o => o.event.call?.map Invocation.id

private def replyMatches (expected actual : Option Data.ClockedStore.Response) : Bool :=
  match expected, actual with
  | none, none => true
  | some (.ok a), some (.ok b) => a == b
  | some (.error a), some (.error b) => decide (a = b)
  | _, _ => false

#guard match runWire limits initial clients schedule with
  | some (observations, final) =>
    ids observations == [some 40, some 5, none, some 42, none, some 71, some 8, some 9, none, some 19, some 11] &&
    (observations.map (·.after.now.val) == [999, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1001, 1001, 1001]) &&
    (List.zipWith replyMatches
      [some (.ok (.integer 5)), some (.error (.data .wrongType)), none, some (.ok (.integer 0)),
        none, some (.ok (.bulk (binary ++ [7]))), some (.ok (.integer 1)), some (.ok .ok),
        none, some (.ok .null), some (.ok (.integer 1))]
      (observations.map Observation.reply)).all id &&
    (observations[0]?.map (fun o => o.after.deadline key) == some (some t1000)) &&
    (observations[1]?.map (fun o => o.after.deadline listKey) == some (some t1100)) &&
    (observations[4]?.map (fun o => (o.after.entries sampled).isNone) == some true) &&
    (observations[6]?.map (fun o => (o.after.entries immediate).isNone) == some true) &&
    (observations[7]?.map (fun o => o.after.deadline overwritten) == some none) &&
    (observations[8]?.map (fun o => (o.after.entries key).isSome) == some true) &&
    decide (final.entries key = none ∧ final.entries overdue = none ∧ final.entries listKey = none ∧
      final.entries untouched = some ⟨.string binary, some t1000⟩ ∧ final.visible untouched = none ∧
      final.entries overwritten = some ⟨.string binary, none⟩)
  | none => false

-- A pending/rejected frame, a bad program order, and a backward clock have no clean replay.
#guard (runWire limits initial [⟨1, ascii "PERSIST k extra\n", [⟨0, 0, 1⟩]⟩] [.call 0]).isNone
#guard (runWire limits initial [⟨1, ascii "GET k", [⟨0, 0, 1⟩]⟩] [.call 0]).isNone
#guard (runWire limits initial clients (.call 1 :: schedule.drop 1)).isNone
#guard (runWire limits initial [] [.advance t1001, .advance t1000]).isNone

end Silmaril.Servers.Redis.WireHistory.Clocked
