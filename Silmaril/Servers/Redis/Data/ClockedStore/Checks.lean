module

import Silmaril.Servers.Redis.Data.ClockedStore.Thms
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
meta import Silmaril.Servers.Redis.Data.Defs
meta import Silmaril.Servers.Redis.Data.ClockedStore.Defs

namespace Silmaril.Servers.Redis.Data.ClockedStore

open Lifetime (Millis)
open Lifetime.Expiry (Setter Query)

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def key : Key := [0, 255]
private def other : Key := [255, 0]
private def time100 : Millis := ⟨100, by decide⟩
private def time101 : Millis := ⟨101, by decide⟩
private def time1500 : Millis := ⟨1500, by decide⟩
private def empty : Database := Database.ofStore time100 Data.Store.empty
private def run (db : Database) (command : Command) : Response × Database :=
  step Limits.default db command
private def setExpiryCmd (setter : Setter) (argument : String) (options : List String := []) : Command :=
  .at key (.setExpiry setter (bytes argument) (options.map bytes))
private def query (db : Database) (q : Query) : Response := (run db (.at key (.query q))).1
private def expiring (value : Data.Value) : Database := empty.write key (some ⟨value, some time1500⟩)
private def score : SortedSets.Score := ⟨0, by decide, by decide⟩
private def zset : SortedSets.SortedSet := ⟨[⟨[1], score⟩], by decide, by decide⟩
private def allValues : List Data.Value := [
  .string [1], .list [1] [], .hash ⟨[([1], [2])], by decide, by decide⟩,
  .memberSet ⟨[[1]], by decide, by decide⟩, .sortedSet zset,
  .array ⟨[(17, [2])]⟩, .stream ⟨[], ⟨1, 0⟩⟩]

private def metadataTrace (value : Data.Value) :=
  let db := empty.write key (some ⟨value, none⟩)
  let (assigned, db) := run db (setExpiryCmd .expireat "2" ["nx"])
  let (extended, db) := run db (setExpiryCmd .pexpireat "2500" ["XX", "gT"])
  let before := query db .expiretime
  let (removed, db) := run db (.at key .persist)
  (assigned, extended, before, removed, query db .pttl, db.store key)

-- Every constructor uses the same metadata semantics, including a retained empty stream.
#guard allValues.all fun value =>
  let (assigned, extended, expiryTime, removed, ttl, retained) := metadataTrace value
  let integers := [assigned, extended, expiryTime, removed, ttl].map fun reply =>
    match reply with
    | .ok (.integer n) => some n
    | _ => none
  decide (integers = [some 1, some 1, some 3, some 1, some (-1)] ∧ retained = some value)

-- Lookup, active sampling, and setters disagree in the specified ways at equality.
example : let db := (expiring (.string [1])).advance time1500
    let (reply, afterLookup) := run db (.at key (.value .get))
    let (rejected, afterGuard) := run afterLookup (setExpiryCmd .pexpire "0" ["XX", "GT"])
    let (accepted, afterSetter) := run afterGuard (setExpiryCmd .pexpire "0" ["XX"])
    (reply, query afterLookup .pttl, rejected, afterGuard.deadline key, accepted,
      afterSetter.entries key, query (db.sample key) .pttl) =
      (.ok (.bulk [1]), .ok (.integer 0), .ok (.integer 0), some time1500,
        .ok (.integer 1), none, .ok (.integer (-2))) := rfl

example : let db := expiring (.string [1])
    let (reply, next) := run db (setExpiryCmd .pexpireat "1500")
    (reply, next.entries key, (db.sample key).entries key) =
      (.ok (.integer 1), db.entries key, db.entries key) := rfl

example : let db := (expiring (.string [1])).write other (some ⟨.list [9] [], some time100⟩)
    let db := db.advance time101
    let (reply, next) := run db (.at key (.value (.set [1])))
    (reply, next.store key, next.deadline key, next.store other, next.logicalStore other) =
    (.ok .ok, some (.string [1]), none, some (.list [9] []), none) := rfl

example : let db := (expiring (.string [1])).write other (some ⟨.list [9] [], some time100⟩)
    let (reply, next) := run (db.advance time101) (.del other [key, key, other])
    (reply, next.entries key, next.entries other) = (.ok (.integer 1), none, none) := rfl

example : let db := expiring (.list [1] [])
    let (pushed, db) := run db (.at key (.value (.lpush [2] [[3]])))
    let (first, db) := run db (.at key (.value .lpop))
    let (second, db) := run db (.at key (.value .lpop))
    let saved := db.deadline key
    let (last, db) := run db (.at key (.value .lpop))
    (pushed, first, second, saved, last, db.entries key) =
    (.ok (.integer 3), .ok (.bulk [3]), .ok (.bulk [2]), some time1500, .ok (.bulk [1]), none) := rfl

set_option maxRecDepth 1600 in
example : let db := expiring (.sortedSet zset)
    let (single, db) := run db (.at key (.sorted (.zscore [1])))
    let (many, db) := run db (.at key (.sorted (.zmscore [1] [[2], [1]])))
    let (count, db) := run db (.at key (.sorted (.zcount ⟨score, false⟩ ⟨score, false⟩)))
    let (openCount, db) := run db (.at key (.sorted (.zcount ⟨score, true⟩ ⟨score, false⟩)))
    let (miss, db) := run db (.at key (.sorted (.zrem [2] [])))
    let saved := db.deadline key
    let (last, db) := run db (.at key (.sorted (.zrem [1] [[1]])))
    (single, many, count, openCount, miss, saved, last, db.entries key) =
    (.ok (.score score), .ok (.array [.score score, .null, .score score]), .ok (.integer 1),
      .ok (.integer 0), .ok (.integer 0), some time1500, .ok (.integer 1), none) := rfl

example : let db := expiring (.list [1] [])
    let (wrong, db) := run db (.at key (.value (.append [2])))
    let saved := db.deadline key
    let (changed, db) := run db (.at key (.value (.set [2])))
    (wrong, saved, changed, db.entries key) =
    (.error (.data .wrongType), some time1500, .ok .ok, some ⟨.string [2], none⟩) := rfl

example : let (created, db) := run empty (.at key (.value (.append [])))
    (created, db.entries key, query db .pttl, query empty .pttl) =
    (.ok (.integer 0), some ⟨.string [], none⟩, .ok (.integer (-1)), .ok (.integer (-2))) := rfl

example : let db := expiring (.string [1, 2])
    let (appended, db) := run db (.at key (.value (.append [3])))
    let (range, db) := run db (.at key (.value (.getrange (-2) (-1))))
    let (length, db) := run db (.at key (.value (.setrange 4 [4])))
    (appended, range, length, db.entries key) =
    (.ok (.integer 3), .ok (.bulk [2, 3]), .ok (.integer 5),
      some ⟨.string [1, 2, 3, 0, 4], some time1500⟩) := rfl

example : let db := (empty.write key (some ⟨.string [1], some time100⟩)).advance time101
    let (getError, db) := run db (.at key (.value (.getrange 0 9223372036854775808)))
    let (offsetError, db) := run db (.at key (.value (.setrange (-1) [2])))
    let (optionError, db) := run db (.at key (.setExpiry .pexpire [0x2b] [[0x47, 0, 0x54]]))
    let (overflow, db) := run db (setExpiryCmd .pexpire "9223372036854775807" ["XX"])
    let saved := db.deadline key
    let (sizeError, db) := run db (.at key (.value (.setrange 9223372036854775807 [2])))
    (getError, offsetError, optionError, overflow, saved, sizeError, db.entries key) =
    (.error (.data .invalidInteger), .error (.data .offsetOutOfRange),
      .error (.option (.unsupported [0x47])), .error .invalidExpireTime, some time100,
      .error (.data .stringTooLarge), none) := rfl

example : let db := expiring (.string [1])
    let (_, db) := run db (setExpiryCmd .pexpire "499")
    let ttl499 := query db .ttl
    let (_, db) := run db (setExpiryCmd .pexpire "500")
    let ttl500 := query db .ttl
    let (_, db) := run db (setExpiryCmd .pexpireat "9223372036854775807")
    (ttl499, ttl500, query db .pexpiretime, query db .expiretime) =
    (.ok (.integer 0), .ok (.integer 1), .ok (.integer 9223372036854775807),
      .ok (.integer 9223372036854776)) := rfl

end Silmaril.Servers.Redis.Data.ClockedStore
