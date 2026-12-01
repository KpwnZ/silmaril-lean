module

import Silmaril.Servers.Redis.Data.Stream.AddMinID.Thms

/-! Kernel-checked boundary examples for `XADD key MINID [=] cutoff <ms>-<seq> field value ...`
with an exact cutoff and the default reference policy. -/

namespace Silmaril.Servers.Redis.Data.Stream.AddMinID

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
private def xadd (cutoff : ID) (new : Entry) : Command := .xaddMinID key cutoff new
private def stream (command : Stream.Command) : Command :=
  .base (.base (.base (.base (.explicit command))))
private def generated (spec : Generated.IDSpec) : Command :=
  .base (.base (.base (.base (.xadd key spec pair))))
private def at_ (result : Response × Store) : Response × Option Data.Value :=
  (result.1, result.2 key)
private def holds (value : Value) : Option Data.Value := some (.stream value)

-- Missing key: created. A cutoff equal to the new ID keeps it; one above removes it at once.
example : at_ (step 0 empty (xadd .min a)) = (.ok (ID.reply ⟨1, 1⟩), holds ⟨[a], ⟨1, 1⟩⟩) := rfl
example : at_ (step 0 empty (xadd ⟨1, 1⟩ a)) = (.ok (ID.reply ⟨1, 1⟩), holds ⟨[a], ⟨1, 1⟩⟩) :=
  rfl
example : at_ (step 0 empty (xadd ⟨1, 2⟩ a)) = (.ok (ID.reply ⟨1, 1⟩), holds ⟨[], ⟨1, 1⟩⟩) := rfl
example : at_ (step 0 empty (xadd ID.max a)) = (.ok (ID.reply ⟨1, 1⟩), holds ⟨[], ⟨1, 1⟩⟩) := rfl
example : (step 0 empty (xadd ID.max a)).2 other = none := rfl

-- Precedence: 0-0, then WRONGTYPE, then exhausted, then not increasing, at any cutoff.
example : step 0 strings (xadd .min (entry .min)) = (.error .streamZeroID, strings) := rfl
example : step 0 strings (xadd ID.max (entry .min)) = (.error .streamZeroID, strings) := rfl
example : step 0 empty (xadd ⟨5, 0⟩ (entry .min)) = (.error .streamZeroID, empty) := rfl
example : step 0 live (xadd ⟨5, 0⟩ (entry .min)) = (.error .streamZeroID, live) := rfl
example : step 0 strings (xadd .min d) = (.error .wrongType, strings) := rfl
example : step 0 strings (xadd ID.max d) = (.error .wrongType, strings) := rfl
example : step 0 full (xadd .min d) = (.error .streamIDExhausted, full) := rfl
example : step 0 full (xadd ID.max (entry ID.max)) = (.error .streamIDExhausted, full) := rfl
-- Equal to, or below, the last-generated 9-0 though above every live entry.
example : step 0 live (xadd .min (entry last)) = (.error .streamIDNotIncreasing, live) := rfl
example : step 0 live (xadd ID.max (entry ⟨5, 0⟩)) = (.error .streamIDNotIncreasing, live) := rfl
example : step 0 live (xadd ⟨1, 0⟩ c) = (.error .streamIDNotIncreasing, live) := rfl

-- Append then trim: the reply is the appended ID, the prefix strictly below the cutoff goes.
example : at_ (step 0 live (xadd .min d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[a, b, c, d], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd ⟨1, 0⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[a, b, c, d], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd ⟨1, 2⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[b, c, d], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd ⟨1, 3⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[c, d], ⟨9, 1⟩⟩) := rfl
-- Cutoffs at the retained last-generated ID and between it and the new ID.
example : at_ (step 0 live (xadd last d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[d], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd ⟨9, 1⟩ repeated)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[repeated], ⟨9, 1⟩⟩) := rfl
-- A cutoff above the new ID keeps the key, empty, with the appended ID as last-generated.
example : at_ (step 0 live (xadd ⟨9, 2⟩ d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (xadd ID.max d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 (stored ⟨[], last⟩) (xadd ⟨10, 0⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) := rfl
-- The maximum ID is accepted once; at the maximum cutoff it is kept.
example : at_ (step 0 live (xadd ID.max (entry ID.max))) =
    (.ok (ID.reply ID.max), holds ⟨[entry ID.max], ID.max⟩) := rfl

-- Store composition with the landed explicit XADD and XTRIM MINID, without the XTRIM reply.
example : at_ (step 0 live (xadd ⟨1, 3⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩),
      (TrimMinID.step 0 (Stream.step live (.xadd key d)).2 (.xtrimMinID key ⟨1, 3⟩)).2 key) :=
  rfl
example : (TrimMinID.step 0 (Stream.step live (.xadd key d)).2 (.xtrimMinID key ⟨1, 3⟩)).1 =
    .ok (.integer 2) := rfl
example : at_ (step 0 live (xadd ⟨9, 2⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩),
      (TrimMinID.step 0 (Stream.step live (.xadd key d)).2 (.xtrimMinID key ⟨9, 2⟩)).2 key) :=
  rfl
-- MINID 0-0 is plain XADD; the matching XADD MAXLEN gives the same step.
example : step 0 live (xadd .min d) = Stream.step live (.xadd key d) := rfl
example : step 0 live (xadd ⟨1, 3⟩ d) = AddMaxLen.step 0 live (.xaddMaxLen key 2 d) := rfl
example : step 0 live (xadd ⟨9, 2⟩ d) = AddMaxLen.step 0 live (.xaddMaxLen key 0 d) := rfl

-- Later commands on the state left by a cutoff above the new ID.
private def drained : Store := (step 0 live (xadd ⟨20, 0⟩ d)).2
example : step 0 drained (stream (.xlen key)) = (.ok (.integer 0), drained) := rfl
example : step 0 drained (stream (.xrange key .minimum .maximum)) =
    (.ok (.array []), drained) := rfl
example : step 0 drained (stream (.xadd key d)) = (.error .streamIDNotIncreasing, drained) := rfl
example : step 0 drained (xadd .min d) = (.error .streamIDNotIncreasing, drained) := rfl
example : step 0 drained (xadd .min c) = (.error .streamIDNotIncreasing, drained) := rfl
example : step 0 drained (.base (.xaddMaxLen key 1 d)) =
    (.error .streamIDNotIncreasing, drained) := rfl
-- An ID below the earlier cutoff but above the appended ID is accepted, and kept by 0-0.
example : at_ (step 0 drained (stream (.xadd key (entry ⟨9, 2⟩)))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : at_ (step 0 drained (xadd .min (entry ⟨10, 0⟩))) =
    (.ok (ID.reply ⟨10, 0⟩), holds ⟨[entry ⟨10, 0⟩], ⟨10, 0⟩⟩) := rfl
-- Generated XADD continues from 9-1, not from the clock or the cutoff.
example : at_ (step 5 drained (generated .auto)) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : at_ (step 5 drained (generated (.milliseconds 9))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : step 5 drained (generated (.milliseconds 8)) =
    (.error .streamIDNotIncreasing, drained) := rfl

-- A timed schedule mixing trimmed XADD, plain XADD, XTRIM, XDEL and reads.
example :
    let (log, final) := run empty
      [(1, (5, xadd .min (entry ⟨1, 0⟩))), (2, (5, xadd ⟨1, 0⟩ (entry ⟨2, 0⟩))),
       (3, (5, xadd ⟨2, 0⟩ (entry ⟨3, 0⟩))), (4, (5, stream (.xlen key))),
       (5, (5, .base (.base (.xtrimMinID key ⟨3, 0⟩)))), (6, (5, xadd ⟨5, 0⟩ (entry ⟨4, 0⟩))),
       (7, (5, stream (.xlen key))), (8, (5, xadd .min (entry ⟨4, 0⟩))),
       (9, (6, generated .auto)),
       (10, (6, stream (.xdel key ⟨6, 0⟩ []))), (11, (6, xadd ⟨6, 0⟩ (entry ⟨6, 0⟩))),
       (12, (6, xadd ⟨6, 1⟩ (entry ⟨6, 1⟩)))]
    (log.map (·.resp), final key) =
      ([(.ok (ID.reply ⟨1, 0⟩) : Response), .ok (ID.reply ⟨2, 0⟩), .ok (ID.reply ⟨3, 0⟩),
        .ok (.integer 2), .ok (.integer 1), .ok (ID.reply ⟨4, 0⟩), .ok (.integer 0),
        .error .streamIDNotIncreasing, .ok (ID.reply ⟨6, 0⟩), .ok (.integer 1),
        .error .streamIDNotIncreasing, .ok (ID.reply ⟨6, 1⟩)],
       some (.stream ⟨[entry ⟨6, 1⟩], ⟨6, 1⟩⟩)) := rfl

end Silmaril.Servers.Redis.Data.Stream.AddMinID
