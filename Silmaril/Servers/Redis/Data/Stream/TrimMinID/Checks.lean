module

import Silmaril.Servers.Redis.Data.Stream.TrimMinID.Thms

/-! Kernel-checked boundary examples for exact `XTRIM key MINID [=] id`. The cutoffs are
typed IDs; an abbreviated `<ms>` token decodes to `⟨ms, 0⟩` in Redis's parser, which is
probed, not modeled. -/

namespace Silmaril.Servers.Redis.Data.Stream.TrimMinID

private def key : Key := [0, 255]
private def pair : Bytes × Bytes := ([102], [118])
private def entry (id : ID) : Entry := ⟨id, pair, []⟩
private def a : Entry := entry ⟨1, 1⟩
private def b : Entry := entry ⟨1, 2⟩
private def c : Entry := entry ⟨2, 0⟩
private def top : Entry := entry ID.max
/-- An earlier XDEL left the last-generated ID above the live entries. -/
private def last : ID := ⟨9, 0⟩
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [123]
private def stored (value : Value) : Store := empty.write key (some (.stream value))
private def live : Store := stored ⟨[a, b, c], last⟩
/-- `b` was deleted by XDEL: its ID is a tombstone, not a live entry. -/
private def tombstoned : Store := stored ⟨[a, c], last⟩
private def drained : Store := stored ⟨[], last⟩
private def topped : Store := stored ⟨[a, top], ID.max⟩
private def xtrim (cutoff : ID) : Command := .xtrimMinID key cutoff
private def generated (command : Generated.Command) : Command := .base (.base command)
private def stream (command : Stream.Command) : Command := generated (.explicit command)
/-- Reply and the value at `key`. Stores are functions, so writes are compared pointwise. -/
private def at_ (result : Response × Store) : Response × Option Data.Value :=
  (result.1, result.2 key)
private def holds (value : Value) : Option Data.Value := some (.stream value)

-- Missing key: integer 0, nothing created, at both extreme cutoffs.
example : step 0 empty (xtrim ID.min) = (.ok (.integer 0), empty) := rfl
example : step 0 empty (xtrim ID.max) = (.ok (.integer 0), empty) := rfl

-- Wrong type at every cutoff; the typed cutoff has no range error.
example : step 0 strings (xtrim ID.min) = (.error .wrongType, strings) := rfl
example : step 0 strings (xtrim ID.max) = (.error .wrongType, strings) := rfl

-- No-op: nothing is below 0-0, and an equal first ID stays.
example : step 0 live (xtrim ID.min) = (.ok (.integer 0), live) := rfl
example : step 0 live (xtrim ⟨1, 0⟩) = (.ok (.integer 0), live) := rfl
example : step 0 live (xtrim ⟨1, 1⟩) = (.ok (.integer 0), live) := rfl
example : step 0 drained (xtrim ID.max) = (.ok (.integer 0), drained) := rfl

-- Threshold equality: entries strictly below go, the equal one stays.
example : at_ (step 0 live (xtrim ⟨1, 2⟩)) = (.ok (.integer 1), holds ⟨[b, c], last⟩) := rfl
example : at_ (step 0 live (xtrim ⟨2, 0⟩)) = (.ok (.integer 2), holds ⟨[c], last⟩) := rfl
-- Lexicographic order: `1-(2^64-1)` is below `2-0`.
example : at_ (step 0 live (xtrim ⟨1, ID.maxComponent⟩)) =
    (.ok (.integer 2), holds ⟨[c], last⟩) := rfl

-- A cutoff equal to a tombstoned ID counts only the live entries below it.
example : at_ (step 0 tombstoned (xtrim ⟨1, 2⟩)) = (.ok (.integer 1), holds ⟨[c], last⟩) :=
  rfl
example : at_ (step 0 tombstoned (xtrim ⟨2, 0⟩)) = (.ok (.integer 1), holds ⟨[c], last⟩) :=
  rfl

-- Full trim keeps an empty stream key and the last-generated ID, at and above it.
example : at_ (step 0 live (xtrim ⟨2, 1⟩)) = (.ok (.integer 3), holds ⟨[], last⟩) := rfl
example : at_ (step 0 live (xtrim ⟨100, 0⟩)) = (.ok (.integer 3), holds ⟨[], last⟩) := rfl
example : at_ (step 0 live (xtrim ID.max)) = (.ok (.integer 3), holds ⟨[], last⟩) := rfl
example : Data.step Limits.default drained (.get key) = (.error .wrongType, drained) := rfl
example : step 0 drained (stream (.xlen key)) = (.ok (.integer 0), drained) := rfl

-- The maximum ID as a cutoff keeps an entry at the maximum ID.
example : at_ (step 0 topped (xtrim ID.max)) = (.ok (.integer 1), holds ⟨[top], ID.max⟩) :=
  rfl
example : step 0 topped (generated (.xadd key .auto pair)) =
    (.error .streamIDExhausted, topped) := rfl

-- Later XADD after a cutoff above the last-generated ID: the cutoff does not raise it.
-- `10-0` lies below the earlier cutoff `100-0` and is still accepted.
private def cut : Store := (step 0 live (xtrim ⟨100, 0⟩)).2
example : step 5 cut (stream (.xadd key c)) = (.error .streamIDNotIncreasing, cut) := rfl
example : at_ (step 5 cut (stream (.xadd key (entry ⟨10, 0⟩)))) =
    (.ok (ID.reply ⟨10, 0⟩), holds ⟨[entry ⟨10, 0⟩], ⟨10, 0⟩⟩) := rfl
example : at_ (step 5 cut (generated (.xadd key .auto pair))) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[entry ⟨9, 1⟩], ⟨9, 1⟩⟩) := rfl
example : at_ (step 5 cut (generated (.xadd key (.milliseconds 9) pair))) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[entry ⟨9, 1⟩], ⟨9, 1⟩⟩) := rfl

-- Exact MAXLEN runs unchanged.
example : at_ (step 0 live (.base (.xtrimMaxLen key 1))) =
    (.ok (.integer 2), holds ⟨[c], last⟩) := rfl
example : step 0 live (.base (.xtrimMaxLen key (2 ^ 63))) = (.error .invalidInteger, live) :=
  rfl

-- A timed schedule mixing XADD, MINID, MAXLEN, XDEL and reads.
example :
    let (log, final) := run empty
      [(1, (5, generated (.xadd key .auto pair))), (2, (5, generated (.xadd key .auto pair))),
       (3, (5, generated (.xadd key .auto pair))), (4, (5, xtrim ⟨5, 1⟩)),
       (5, (5, stream (.xlen key))), (6, (5, xtrim ⟨5, 1⟩)),
       (7, (5, stream (.xdel key ⟨5, 1⟩ []))), (8, (5, .base (.xtrimMaxLen key 0))),
       (9, (4, generated (.xadd key .auto pair))), (10, (4, xtrim ID.max))]
    (log.map (·.resp), final key) =
      ([(.ok (ID.reply ⟨5, 0⟩) : Response), .ok (ID.reply ⟨5, 1⟩), .ok (ID.reply ⟨5, 2⟩),
        .ok (.integer 1), .ok (.integer 2), .ok (.integer 0), .ok (.integer 1),
        .ok (.integer 1), .ok (ID.reply ⟨5, 3⟩), .ok (.integer 1)],
       some (.stream ⟨[], ⟨5, 3⟩⟩)) := rfl

end Silmaril.Servers.Redis.Data.Stream.TrimMinID
