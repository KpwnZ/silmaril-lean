module

import Silmaril.Servers.Redis.WireExec.Clocked.Thms
meta import Silmaril.Servers.Redis.WireExec.Clocked.Defs

namespace Silmaril.Servers.Redis.WireExec.Clocked

open ListArgv (ascii)
open Data (Limits)
open Data.ClockedStore (Database Response)
open Lifetime (Millis)
open WireHistory (Slot)
open WireHistory.Clocked (Schedule)

private def limits := Limits.default
private def t10 : Millis := ⟨10, by decide⟩
private def t20 : Millis := ⟨20, by decide⟩
private def t21 : Millis := ⟨21, by decide⟩
private def fresh := ascii "fresh"
private def sampled := ascii "sampled"
private def passive := ascii "passive"
private def oversized := ascii "oversized"
private def untouched := ascii "untouched"
private def initial : Database :=
  [sampled, passive, oversized, untouched].foldl
    (fun db key => db.write key (some ⟨.string (ascii "old"), some t20⟩))
    (Database.ofStore t10 Data.Store.empty)

private def slot (id position : Nat) : Slot := ⟨id, position, 40 + position⟩

private def queuedSlots : List Slot :=
  [(17, 1), (3, 2), (50, 3), (19, 4), (2, 5), (36, 6), (8, 7), (4, 8), (5, 9)].map
    fun (id, position) => slot id position

private def tx : ClientLog :=
  ⟨4, ascii ("mUlTi\r\nPEXPIRE fresh 500\r\nPEXPIRE fresh bad\r\nAPPEND fresh !\r\n" ++
      "LPOP fresh\r\nGET passive\r\nSETRANGE oversized 536870912 x\r\n" ++
      "ZMSCORE missing a b\r\nTTL fresh\r\nPTTL fresh\r\nExEc\r\nGET fresh\r\n"),
    .transaction [] (slot 90 0) queuedSlots (slot 71 10) [slot 27 11]⟩

private def peer : ClientLog :=
  ⟨9, ascii "SET fresh v\r\n", .commands [slot 83 12]⟩

private def left : Schedule := [.call 0, .call 0, .advance t20, .sample sampled, .call 10]
private def right : Schedule :=
  List.replicate 8 (.call 0) ++ [.advance t21, .call 0, .call 0]

private def shellReply (o : Observation) : Option String :=
  match o.reply with
  | none => none
  | some .multiOK => some "OK"
  | some .queued => some "QUEUED"
  | some (.command _) => some "command"
  | some (.exec _) => some "exec"

private def retained (db : Database) (key : Key) (value : Bytes) (deadline : Option Nat) : Bool :=
  match db.entries key with
  | some ⟨.string bytes, expires⟩ => bytes == value && expires.map (·.val) == deadline
  | _ => false

private def replyMatches : Response → Response → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => decide (a = b)
  | _, _ => false

private def slotMetadata (slot : Slot) : Nat × Nat × Nat := (slot.id, slot.invoked, slot.returned)

private def check (observations : List Observation) (final : Database) : Bool := Id.run do
  let [multi, queued, advance, sample, write, _, _, _, _, _, _, _, _, later, exec, read] := observations
    | return false
  let some (.exec replies) := exec.reply | return false
  let [setExpiry, badNumber, append, wrongType, get, grow, _, _, _] := exec.slots | return false
  let wanted : List Response :=
    [.ok (.integer 1), .error .integerOutOfRange, .ok (.integer 2), .error (.data .wrongType),
      .ok .null, .error (.data .stringTooLarge), .ok (.array [.null, .null]),
      .ok (.integer 1), .ok (.integer 500)]
  let some (.command (.ok (.bulk value))) := read.reply | return false
  return
    (observations.filterMap (WireHistory.Clocked.Event.call? ∘ Observation.event)).map Invocation.id ==
      [90, 17, 83, 3, 50, 19, 2, 36, 8, 4, 5, 71, 27] &&
    observations.map shellReply ==
      ([some "OK", some "QUEUED", none, none, some "command"] ++
        List.replicate 8 (some "QUEUED") ++ [none, some "exec", some "command"]) &&
    (multi.after.entries fresh).isNone && (queued.after.entries fresh).isNone &&
    retained advance.after sampled (ascii "old") (some 20) && (sample.after.entries sampled).isNone &&
    retained write.after fresh (ascii "v") none &&
    retained later.after passive (ascii "old") (some 20) &&
    exec.slots.map (slotMetadata ∘ frameSlot ∘ ExecutedSlot.origin) == queuedSlots.map slotMetadata &&
    replies.isEqv wanted replyMatches && (exec.slots.map ExecutedSlot.reply).isEqv wanted replyMatches &&
    exec.slots.all (fun s => s.after.now.val == 21) && exec.after.now.val == 21 &&
    retained setExpiry.after fresh (ascii "v") (some 521) &&
    retained badNumber.after fresh (ascii "v") (some 521) &&
    retained append.after fresh (ascii "v!") (some 521) &&
    retained wrongType.after fresh (ascii "v!") (some 521) &&
    (get.after.entries passive).isNone && (get.after.entries oversized).isSome &&
    (grow.after.entries oversized).isNone &&
    value == ascii "v!" && retained final fresh value (some 521) &&
    retained final untouched (ascii "old") (some 20) &&
    (final.entries passive).isNone && (final.entries oversized).isNone

#guard match runWire limits initial [tx, peer] (left ++ right) with
  | some (observations, final) => check observations final
  | none => false

-- Split while the queue is open. The second half uses the first half's pending
-- frame and database, after the advance, sample and independent write.
#guard (do
  let history ← decodeHistory limits [tx, peer]
  let schedule := left ++ right
  let order ← Trace.scSchedule? history (schedule.filterMap WireHistory.Clocked.Event.call?)
  let events ← tape schedule order
  let (front, mid) ← run limits (Session.start initial) (events.take left.length)
  let (back, last) ← run limits mid (events.drop left.length)
  return (mid.pending tx.client).any (fun rev => rev.map Invocation.id == [17]) &&
    mid.db.now.val == 20 && (last.pending tx.client).isNone && check (front ++ back) last.db
  : Option Bool) == some true

private def empty (bytes : String) : ClientLog :=
  ⟨1, ascii bytes, .transaction [] (slot 1 0) [] (slot 9 1) []⟩

#guard match runWire limits initial [empty "MULTI\r\nEXEC\r\n"] [.call 0, .advance t20, .call 0] with
  | some ([⟨_, some .multiOK, [], _⟩, ⟨_, none, [], _⟩, ⟨_, some (.exec []), [], db⟩], final) =>
    db.now.val == 20 && retained final passive (ascii "old") (some 20)
  | _ => false

-- Missing frames, suffix bytes, wrong arity, backdated advances and a choice
-- that tries to schedule an enqueue ahead of MULTI all reject.
#guard (decodeHistory limits [empty "MULTI\r\n"]).isNone
#guard (decodeHistory limits [empty "MULTI\r\nEXEC\r\nGET fresh\r\n"]).isNone
#guard (decodeHistory limits [{ tx with bytes := ascii ("MULTI\r\nPEXPIRE fresh\r\n") ++
  (tx.bytes.drop (ascii "mUlTi\r\nPEXPIRE fresh 500\r\n").length) }]).isNone
#guard (runWire limits initial [tx, peer] (.call 1 :: (left ++ right).drop 1)).isNone
#guard (runWire limits initial [empty "MULTI\r\nEXEC\r\n"] [.call 0, .advance t20, .advance t10, .call 0]).isNone

private def maxTime : Millis := ⟨Lifetime.maxMillis, by decide⟩
private def maxDeadline : Database :=
  initial.write fresh (some ⟨.string [], some maxTime⟩)

example : RoundingSafe maxDeadline (.at fresh (.query .pttl)) := True.intro
example : RoundingSafe maxDeadline (.at fresh (.query .pexpiretime)) := True.intro
example : ¬ RoundingSafe maxDeadline (.at fresh (.query .ttl)) := by
  intro safe
  have h := safe ⟨.string [], some maxTime⟩ (by decide) maxTime (by decide)
  exact (by decide : ¬ (Lifetime.maxMillis - 10 ≤ Lifetime.maxMillis - 500)) h
example : ¬ RoundingSafe maxDeadline (.at fresh (.query .expiretime)) := by
  intro safe
  exact (by decide : ¬ (Lifetime.maxMillis ≤ Lifetime.maxMillis - 500))
    (safe ⟨.string [], some maxTime⟩ (by decide) maxTime (by decide))

end Silmaril.Servers.Redis.WireExec.Clocked
