module

import Silmaril.Servers.Redis.Data.Stream.AddMaxLen.Thms

/-! Kernel-checked boundary examples for `XADD key MAXLEN [=] count <ms>-<seq> field value ...`
with an exact cutoff and the default reference policy. -/

namespace Silmaril.Servers.Redis.Data.Stream.AddMaxLen

private def key : Key := [0, 255]
private def other : Key := [7]
private def pair : Bytes × Bytes := ([102], [118])
private def entry (id : ID) : Entry := ⟨id, pair, []⟩
private def a : Entry := entry ⟨1, 1⟩
private def b : Entry := entry ⟨1, 2⟩
private def c : Entry := entry ⟨2, 0⟩
private def d : Entry := entry ⟨9, 1⟩
/-- Repeated field names stay in argument order. -/
private def repeated : Entry := ⟨⟨9, 1⟩, pair, [([102], [119]), ([0], [])]⟩
/-- An earlier XDEL left the last-generated ID above the live entries. -/
private def last : ID := ⟨9, 0⟩
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [123]
private def stored (value : Value) : Store := empty.write key (some (.stream value))
private def live : Store := stored ⟨[a, b, c], last⟩
private def full : Store := stored ⟨[], ID.max⟩
private def xadd (maxlen : Nat) (new : Entry) : Command := .xaddMaxLen key maxlen new
private def stream (command : Stream.Command) : Command := .base (.base (.base (.explicit command)))
private def at_ (result : Response × Store) : Response × Option Data.Value :=
  (result.1, result.2 key)
private def holds (value : Value) : Option Data.Value := some (.stream value)

-- Missing key: created, even when MAXLEN 0 removes the new entry at once.
example : at_ (step 0 empty (xadd 0 a)) = (.ok (ID.reply ⟨1, 1⟩), holds ⟨[], ⟨1, 1⟩⟩) := rfl
example : at_ (step 0 empty (xadd 1 a)) = (.ok (ID.reply ⟨1, 1⟩), holds ⟨[a], ⟨1, 1⟩⟩) := rfl
example : at_ (step 0 empty (xadd (2 ^ 63 - 1) a)) =
    (.ok (ID.reply ⟨1, 1⟩), holds ⟨[a], ⟨1, 1⟩⟩) := rfl
example : (step 0 empty (xadd 0 a)).2 other = none := rfl

-- Precedence: count range, then 0-0, then WRONGTYPE, then exhausted, then not increasing.
example : step 0 strings (xadd (2 ^ 63) (entry .min)) = (.error .invalidInteger, strings) := rfl
example : step 0 empty (xadd (2 ^ 64) (entry .min)) = (.error .invalidInteger, empty) := rfl
example : step 0 full (xadd (2 ^ 63) d) = (.error .invalidInteger, full) := rfl
example : step 0 strings (xadd 0 (entry .min)) = (.error .streamZeroID, strings) := rfl
example : step 0 empty (xadd 0 (entry .min)) = (.error .streamZeroID, empty) := rfl
example : step 0 live (xadd 0 (entry .min)) = (.error .streamZeroID, live) := rfl
example : step 0 strings (xadd 0 d) = (.error .wrongType, strings) := rfl
example : step 0 full (xadd 0 d) = (.error .streamIDExhausted, full) := rfl
example : step 0 full (xadd 0 (entry ID.max)) = (.error .streamIDExhausted, full) := rfl
-- Equal to, or below, the last-generated 9-0 though above every live entry.
example : step 0 live (xadd 0 (entry last)) = (.error .streamIDNotIncreasing, live) := rfl
example : step 0 live (xadd 5 (entry ⟨5, 0⟩)) = (.error .streamIDNotIncreasing, live) := rfl
example : step 0 live (xadd 1 c) = (.error .streamIDNotIncreasing, live) := rfl

-- Append then trim: the reply is the appended ID, the oldest entries go first.
example : at_ (step 0 live (xadd 2 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[c, d], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd 1 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[d], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd 3 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[b, c, d], ⟨9, 1⟩⟩) :=
  rfl
example : at_ (step 0 live (xadd 4 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[a, b, c, d], ⟨9, 1⟩⟩) :=
  rfl
example : at_ (step 0 live (xadd 1 repeated)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[repeated], ⟨9, 1⟩⟩) := rfl
-- MAXLEN 0 keeps the key, empty, with the appended ID as its last-generated ID.
example : at_ (step 0 live (xadd 0 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 (stored ⟨[], last⟩) (xadd 0 d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) := rfl
-- The maximum ID is accepted once; it stays the last-generated ID after MAXLEN 0.
example : at_ (step 0 live (xadd 0 (entry ID.max))) =
    (.ok (ID.reply ID.max), holds ⟨[], ID.max⟩) := rfl

-- Store composition with the landed explicit XADD and XTRIM MAXLEN, without the XTRIM reply.
example : at_ (step 0 live (xadd 2 d)) =
    (.ok (ID.reply ⟨9, 1⟩),
      (Trim.step 0 (Stream.step live (.xadd key d)).2 (.xtrimMaxLen key 2)).2 key) := rfl
example : (Trim.step 0 (Stream.step live (.xadd key d)).2 (.xtrimMaxLen key 2)).1 =
    .ok (.integer 2) := rfl
example : step 0 live (xadd 9 d) = Stream.step live (.xadd key d) := rfl

-- Later commands on the state left by MAXLEN 0.
private def drained : Store := (step 0 live (xadd 0 d)).2
example : step 0 drained (stream (.xlen key)) = (.ok (.integer 0), drained) := rfl
example : step 0 drained (stream (.xrange key .minimum .maximum)) =
    (.ok (.array []), drained) := rfl
example : step 0 drained (stream (.xadd key d)) = (.error .streamIDNotIncreasing, drained) := rfl
example : step 0 drained (xadd 1 c) = (.error .streamIDNotIncreasing, drained) := rfl
example : at_ (step 0 drained (stream (.xadd key (entry ⟨9, 2⟩)))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : at_ (step 0 drained (xadd 1 (entry ⟨10, 0⟩))) =
    (.ok (ID.reply ⟨10, 0⟩), holds ⟨[entry ⟨10, 0⟩], ⟨10, 0⟩⟩) := rfl
-- Generated XADD continues from 9-1, not from the clock or the trimmed entries.
example : at_ (step 5 drained (.base (.base (.base (.xadd key .auto pair))))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : at_ (step 5 drained (.base (.base (.base (.xadd key (.milliseconds 9) pair))))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : step 5 drained (.base (.base (.base (.xadd key (.milliseconds 8) pair)))) =
    (.error .streamIDNotIncreasing, drained) := rfl

-- A timed schedule mixing trimmed XADD, plain XADD, XTRIM, XDEL and reads.
example :
    let (log, final) := run empty
      [(1, (5, xadd 2 (entry ⟨1, 0⟩))), (2, (5, xadd 2 (entry ⟨2, 0⟩))),
       (3, (5, xadd 2 (entry ⟨3, 0⟩))), (4, (5, stream (.xlen key))),
       (5, (5, .base (.base (.xtrimMaxLen key 1)))), (6, (5, xadd 0 (entry ⟨4, 0⟩))),
       (7, (5, stream (.xlen key))), (8, (5, xadd 5 (entry ⟨4, 0⟩))),
       (9, (6, .base (.base (.base (.xadd key .auto pair))))),
       (10, (6, stream (.xdel key ⟨6, 0⟩ []))), (11, (6, xadd 1 (entry ⟨6, 0⟩)))]
    (log.map (·.resp), final key) =
      ([(.ok (ID.reply ⟨1, 0⟩) : Response), .ok (ID.reply ⟨2, 0⟩), .ok (ID.reply ⟨3, 0⟩),
        .ok (.integer 2), .ok (.integer 1), .ok (ID.reply ⟨4, 0⟩), .ok (.integer 0),
        .error .streamIDNotIncreasing, .ok (ID.reply ⟨6, 0⟩), .ok (.integer 1),
        .error .streamIDNotIncreasing],
       some (.stream ⟨[], ⟨6, 0⟩⟩)) := rfl

end Silmaril.Servers.Redis.Data.Stream.AddMaxLen
