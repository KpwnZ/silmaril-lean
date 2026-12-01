module

import Silmaril.Servers.Redis.Data.Stream.AddNoMkstream.Thms

/-! Kernel-checked boundary examples for `XADD key NOMKSTREAM (MAXLEN|MINID) [=] threshold
<ms>-<seq> field value ...` with an exact trim and the default reference policy. -/

namespace Silmaril.Servers.Redis.Data.Stream.AddNoMkstream

private def key : Key := [0, 255]
private def other : Key := [7]
private def pair : Bytes × Bytes := ([102], [118])
private def entry (id : ID) : Entry := ⟨id, pair, []⟩
private def a : Entry := entry ⟨1, 1⟩
private def b : Entry := entry ⟨1, 2⟩
private def c : Entry := entry ⟨2, 0⟩
private def d : Entry := entry ⟨9, 1⟩
private def zero : Entry := entry .min
/-- An earlier XDEL left the last-generated ID above the live entries. -/
private def last : ID := ⟨9, 0⟩
private def big : Nat := 2 ^ 63
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [123]
private def stored (value : Value) : Store := empty.write key (some (.stream value))
private def live : Store := stored ⟨[a, b, c], last⟩
private def full : Store := stored ⟨[], ID.max⟩
private def maxLen (count : Nat) (new : Entry) : Command := .xaddNoMkstream key (.maxLen count) new
private def minID (cutoff : ID) (new : Entry) : Command := .xaddNoMkstream key (.minID cutoff) new
private def stream (command : Stream.Command) : Command :=
  .base (.base (.base (.base (.base (.explicit command)))))
private def generated (spec : Generated.IDSpec) : Command :=
  .base (.base (.base (.base (.base (.xadd key spec pair)))))
private def at_ (result : Response × Store) : Response × Option Data.Value :=
  (result.1, result.2 key)
private def holds (value : Value) : Option Data.Value := some (.stream value)

-- Before the lookup: the MAXLEN range, then 0-0, whatever the key holds, missing included.
example : step 0 empty (maxLen big a) = (.error .invalidInteger, empty) := rfl
example : step 0 strings (maxLen big a) = (.error .invalidInteger, strings) := rfl
example : step 0 live (maxLen big d) = (.error .invalidInteger, live) := rfl
example : step 0 empty (maxLen big zero) = (.error .invalidInteger, empty) := rfl
example : step 0 empty (maxLen 0 zero) = (.error .streamZeroID, empty) := rfl
example : step 0 empty (maxLen (big - 1) zero) = (.error .streamZeroID, empty) := rfl
example : step 0 strings (maxLen 3 zero) = (.error .streamZeroID, strings) := rfl
example : step 0 empty (minID .min zero) = (.error .streamZeroID, empty) := rfl
example : step 0 empty (minID ID.max zero) = (.error .streamZeroID, empty) := rfl
example : step 0 strings (minID ⟨5, 0⟩ zero) = (.error .streamZeroID, strings) := rfl
example : step 0 live (minID ⟨5, 0⟩ zero) = (.error .streamZeroID, live) := rfl

-- Missing key, checks passed: null, nothing created, at every count and cutoff.
example : step 0 empty (maxLen 0 a) = (.ok .null, empty) := rfl
example : step 0 empty (maxLen (big - 1) a) = (.ok .null, empty) := rfl
example : step 0 empty (maxLen 5 (entry ID.max)) = (.ok .null, empty) := rfl
example : step 0 empty (minID .min a) = (.ok .null, empty) := rfl
example : step 0 empty (minID ID.max a) = (.ok .null, empty) := rfl
example : (step 0 live (.xaddNoMkstream other (.maxLen 0) a)).2 = live := rfl
-- The landed form without NOMKSTREAM creates the key instead.
example : at_ (AddMinID.step 0 empty (.base (.xaddMaxLen key 1 a))) =
    (.ok (ID.reply ⟨1, 1⟩), holds ⟨[a], ⟨1, 1⟩⟩) := rfl

-- Non-stream key: WRONGTYPE, then exhausted and not increasing on a stream.
example : step 0 strings (maxLen 0 a) = (.error .wrongType, strings) := rfl
example : step 0 strings (minID ID.max a) = (.error .wrongType, strings) := rfl
example : step 0 full (maxLen 1 d) = (.error .streamIDExhausted, full) := rfl
example : step 0 full (minID .min (entry ID.max)) = (.error .streamIDExhausted, full) := rfl
example : step 0 live (maxLen 1 (entry last)) = (.error .streamIDNotIncreasing, live) := rfl
example : step 0 live (minID .min (entry ⟨5, 0⟩)) = (.error .streamIDNotIncreasing, live) :=
  rfl

-- Present stream: append and trim, exactly the landed trimmed XADD.
example : at_ (step 0 live (maxLen 2 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[c, d], ⟨9, 1⟩⟩) :=
  rfl
example : step 0 live (maxLen 2 d) = AddMaxLen.step 0 live (.xaddMaxLen key 2 d) := rfl
example : at_ (step 0 live (minID ⟨1, 2⟩ d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[b, c, d], ⟨9, 1⟩⟩) := rfl
example : step 0 live (minID ⟨1, 2⟩ d) = AddMinID.step 0 live (.xaddMinID key ⟨1, 2⟩ d) := rfl
example : at_ (step 0 live (maxLen (big - 1) d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[a, b, c, d], ⟨9, 1⟩⟩) := rfl

-- Full trim keeps the key, empty, with the appended ID as last-generated.
example : at_ (step 0 live (maxLen 0 d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) := rfl
example : at_ (step 0 live (minID ⟨9, 2⟩ d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) :=
  rfl
example : at_ (step 0 live (minID ID.max d)) = (.ok (ID.reply ⟨9, 1⟩), holds ⟨[], ⟨9, 1⟩⟩) :=
  rfl
-- An empty stream left by an earlier trim is present: NOMKSTREAM appends to it.
example : at_ (step 0 (stored ⟨[], last⟩) (maxLen 1 d)) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[d], ⟨9, 1⟩⟩) := rfl
example : step 0 (stored ⟨[], last⟩) (minID .min c) =
    (.error .streamIDNotIncreasing, stored ⟨[], last⟩) := rfl

-- Later commands on the state left by MAXLEN 0.
private def drained : Store := (step 0 live (maxLen 0 d)).2
example : step 0 drained (stream (.xlen key)) = (.ok (.integer 0), drained) := rfl
example : step 0 drained (maxLen 1 d) = (.error .streamIDNotIncreasing, drained) := rfl
example : step 0 drained (minID .min c) = (.error .streamIDNotIncreasing, drained) := rfl
example : step 0 drained (stream (.xadd key d true)) =
    (.error .streamIDNotIncreasing, drained) := rfl
example : at_ (step 0 drained (minID .min (entry ⟨9, 2⟩))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : at_ (step 0 drained (stream (.xadd key (entry ⟨9, 2⟩) true))) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
-- Generated XADD continues from 9-1, not from the clock.
example : at_ (step 5 drained (generated .auto)) =
    (.ok (ID.reply ⟨9, 2⟩), holds ⟨[entry ⟨9, 2⟩], ⟨9, 2⟩⟩) := rfl
example : step 5 drained (generated (.milliseconds 8)) =
    (.error .streamIDNotIncreasing, drained) := rfl
-- Once the key is deleted, NOMKSTREAM replies null again.
private def deleted : Store := drained.write key none
example : step 0 deleted (maxLen 0 (entry ⟨1, 0⟩)) = (.ok .null, deleted) := rfl

-- Legacy forms: MINID 0-0 is the landed NOMKSTREAM explicit XADD, and every older form is
-- unchanged.
example : step 0 empty (minID .min a) = Stream.step empty (.xadd key a true) := rfl
example : step 0 live (minID .min d) = Stream.step live (.xadd key d true) := rfl
example : step 0 strings (minID .min d) = Stream.step strings (.xadd key d true) := rfl
example : step 0 empty (stream (.xadd key a true)) = (.ok .null, empty) := rfl
example : step 0 live (.base (.xaddMinID key ⟨1, 2⟩ d)) =
    AddMinID.step 0 live (.xaddMinID key ⟨1, 2⟩ d) := rfl

-- A timed schedule mixing NOMKSTREAM trims, plain XADD, XDEL and reads.
example :
    let (log, final) := run empty
      [(1, (5, maxLen 1 (entry ⟨1, 0⟩))), (2, (5, stream (.xadd key (entry ⟨1, 0⟩)))),
       (3, (5, maxLen 1 (entry ⟨2, 0⟩))), (4, (5, stream (.xlen key))),
       (5, (5, minID ⟨4, 0⟩ (entry ⟨3, 0⟩))), (6, (5, stream (.xlen key))),
       (7, (5, maxLen 0 (entry ⟨3, 0⟩))), (8, (6, generated .auto)),
       (9, (6, stream (.xdel key ⟨6, 0⟩ []))), (10, (6, minID .min (entry ⟨6, 1⟩)))]
    (log.map (·.resp), final key) =
      ([(.ok .null : Response), .ok (ID.reply ⟨1, 0⟩), .ok (ID.reply ⟨2, 0⟩),
        .ok (.integer 1), .ok (ID.reply ⟨3, 0⟩), .ok (.integer 0),
        .error .streamIDNotIncreasing, .ok (ID.reply ⟨6, 0⟩), .ok (.integer 1),
        .ok (ID.reply ⟨6, 1⟩)],
       some (.stream ⟨[entry ⟨6, 1⟩], ⟨6, 1⟩⟩)) := rfl

end Silmaril.Servers.Redis.Data.Stream.AddNoMkstream
