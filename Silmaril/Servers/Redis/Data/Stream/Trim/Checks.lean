module

import Silmaril.Servers.Redis.Data.Stream.Trim.Thms

/-! Kernel-checked boundary examples for exact `XTRIM key MAXLEN [=] count`. -/

namespace Silmaril.Servers.Redis.Data.Stream.Trim

private def key : Key := [0, 255]
private def pair : Bytes × Bytes := ([102], [118])
private def entry (id : ID) : Entry := ⟨id, pair, []⟩
private def a : Entry := entry ⟨1, 1⟩
private def b : Entry := entry ⟨1, 2⟩
private def c : Entry := entry ⟨2, 0⟩
/-- An earlier XDEL left the last-generated ID above the live entries. -/
private def last : ID := ⟨9, 0⟩
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [123]
private def stored (value : Value) : Store := empty.write key (some (.stream value))
private def live : Store := stored ⟨[a, b, c], last⟩
private def drained : Store := stored ⟨[], last⟩
private def xtrim (maxlen : Nat) : Command := .xtrimMaxLen key maxlen
private def stream (command : Stream.Command) : Command := .base (.explicit command)
/-- Reply and the value at `key`. Stores are functions, so writes are compared pointwise. -/
private def at_ (result : Response × Store) : Response × Option Data.Value :=
  (result.1, result.2 key)
private def holds (value : Value) : Option Data.Value := some (.stream value)

-- Missing key: integer 0, nothing created.
example : step 0 empty (xtrim 0) = (.ok (.integer 0), empty) := rfl
example : step 0 empty (xtrim (2 ^ 63 - 1)) = (.ok (.integer 0), empty) := rfl

-- Wrong type, after the count range check.
example : step 0 strings (xtrim 0) = (.error .wrongType, strings) := rfl
example : step 0 strings (xtrim (2 ^ 63)) = (.error .invalidInteger, strings) := rfl
example : step 0 empty (xtrim (2 ^ 63)) = (.error .invalidInteger, empty) := rfl
example : step 0 live (xtrim (2 ^ 64)) = (.error .invalidInteger, live) := rfl

-- No-op at and above the current length.
example : step 0 live (xtrim 3) = (.ok (.integer 0), live) := rfl
example : step 0 live (xtrim (2 ^ 63 - 1)) = (.ok (.integer 0), live) := rfl
example : step 0 drained (xtrim 0) = (.ok (.integer 0), drained) := rfl

-- Count and order: the oldest entries go first.
example : at_ (step 0 live (xtrim 2)) = (.ok (.integer 1), holds ⟨[b, c], last⟩) := rfl
example : at_ (step 0 live (xtrim 1)) = (.ok (.integer 2), holds ⟨[c], last⟩) := rfl

-- Full trim keeps an empty stream key and the last-generated ID.
example : at_ (step 0 live (xtrim 0)) = (.ok (.integer 3), holds ⟨[], last⟩) := rfl
example : step 0 drained (stream (.xlen key)) = (.ok (.integer 0), drained) := rfl
example : step 0 drained (stream (.xrange key .minimum .maximum)) = (.ok (.array []), drained) :=
  rfl
example : Data.step Limits.default drained (.get key) = (.error .wrongType, drained) := rfl
example : (Data.step Limits.default drained (.del key [key])).1 = .ok (.integer 1) := rfl

-- Later XADD after a full trim: IDs derive from the retained 9-0, not from the clock or
-- the trimmed entries.
example : at_ (step 5 drained (.base (.xadd key .auto pair))) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[entry ⟨9, 1⟩], ⟨9, 1⟩⟩) := rfl
example : at_ (step 5 drained (.base (.xadd key (.milliseconds 9) pair))) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[entry ⟨9, 1⟩], ⟨9, 1⟩⟩) := rfl
example : step 5 drained (.base (.xadd key (.milliseconds 2) pair)) =
    (.error .streamIDNotIncreasing, drained) := rfl
example : step 5 drained (stream (.xadd key c)) = (.error .streamIDNotIncreasing, drained) := rfl
example : at_ (step 5 drained (stream (.xadd key (entry ⟨9, 1⟩)))) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[entry ⟨9, 1⟩], ⟨9, 1⟩⟩) := rfl
example : at_ (step 5 drained (.base (.xadd key .auto pair [] true))) =
    (.ok (ID.reply ⟨9, 1⟩), holds ⟨[entry ⟨9, 1⟩], ⟨9, 1⟩⟩) := rfl

-- A timed schedule mixing XADD, XTRIM, XDEL and reads.
example :
    let (log, final) := run empty
      [(1, (5, .base (.xadd key .auto pair))), (2, (5, .base (.xadd key .auto pair))),
       (3, (5, .base (.xadd key .auto pair))), (4, (5, xtrim 1)),
       (5, (5, stream (.xlen key))), (6, (5, xtrim 1)), (7, (5, xtrim 0)),
       (8, (4, .base (.xadd key .auto pair))), (9, (4, stream (.xdel key ⟨5, 3⟩ []))),
       (10, (4, xtrim 0))]
    (log.map (·.resp), final key) =
      ([(.ok (ID.reply ⟨5, 0⟩) : Response), .ok (ID.reply ⟨5, 1⟩), .ok (ID.reply ⟨5, 2⟩),
        .ok (.integer 2), .ok (.integer 1), .ok (.integer 0), .ok (.integer 1),
        .ok (ID.reply ⟨5, 3⟩), .ok (.integer 1), .ok (.integer 0)],
       some (.stream ⟨[], ⟨5, 3⟩⟩)) := rfl

end Silmaril.Servers.Redis.Data.Stream.Trim
