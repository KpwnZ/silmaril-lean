module

import Silmaril.Servers.Redis.Data.Stream.Generated.Thms

/-! Kernel-checked examples for generated XADD IDs. Each `now` is a logical command time. -/

namespace Silmaril.Servers.Redis.Data.Stream.Generated

private def key : Key := [0, 255]
private def pair : Bytes × Bytes := ([102], [118])
private def max : UInt64 := ID.maxComponent
private def entry (id : ID) : Entry := ⟨id, pair, []⟩
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [123]
private def stored (value : Value) : Store := empty.write key (some (.stream value))
private def at_ (last : ID) : Store := stored ⟨[entry last], last⟩
/-- Deletion keeps the last generated ID above the live entries. -/
private def retained : Store := stored ⟨[entry ⟨3, 0⟩], ⟨1000, 5⟩⟩
private def append (store : Store) (id : ID) : Store :=
  match store key with
  | some (.stream value) => store.write key (some (.stream (value.append (entry id))))
  | _ => store.write key (some (.stream (Value.empty.append (entry id))))
private def ok (store : Store) (id : ID) : Response × Store := (.ok id.reply, append store id)

-- Missing keys: the stream is created from last ID 0-0.
example : step 1000 empty (.xadd key .auto pair) = ok empty ⟨1000, 0⟩ := rfl
example : step 0 empty (.xadd key .auto pair) = ok empty ⟨0, 1⟩ := rfl
example : step 9 empty (.xadd key (.milliseconds 0) pair) = ok empty ⟨0, 1⟩ := rfl
example : step 9 empty (.xadd key (.milliseconds 5) pair) = ok empty ⟨5, 0⟩ := rfl
example : step 9 empty (.xadd key (.milliseconds max) pair) = ok empty ⟨max, 0⟩ := rfl

-- NOMKSTREAM on a missing key replies null without writing.
example : step 9 empty (.xadd key .auto pair [] true) = (.ok .null, empty) := rfl
example : step 9 empty (.xadd key (.milliseconds 0) pair [] true) = (.ok .null, empty) := rfl

-- `0-*` is not a fully explicit ID, so it reaches the type check, unlike explicit `0-0`.
example : step 9 strings (.xadd key (.milliseconds 0) pair) = (.error .wrongType, strings) := rfl
example : step 9 strings (.xadd key .auto pair [] true) = (.error .wrongType, strings) := rfl
example : step 9 strings (.explicit (.xadd key (entry .min))) =
    (.error .streamZeroID, strings) := rfl

-- `*` with an advancing, equal and regressed clock.
example : step 1001 (at_ ⟨1000, 5⟩) (.xadd key .auto pair) = ok (at_ ⟨1000, 5⟩) ⟨1001, 0⟩ := rfl
example : step 1000 (at_ ⟨1000, 5⟩) (.xadd key .auto pair) = ok (at_ ⟨1000, 5⟩) ⟨1000, 6⟩ := rfl
example : step 3 (at_ ⟨1000, 5⟩) (.xadd key .auto pair) = ok (at_ ⟨1000, 5⟩) ⟨1000, 6⟩ := rfl
-- The sequence carries into the milliseconds part instead of failing.
example : step 3 (at_ ⟨7, max⟩) (.xadd key .auto pair) = ok (at_ ⟨7, max⟩) ⟨8, 0⟩ := rfl
-- Derivation reads the retained last-generated ID, not the last live entry.
example : step 3 retained (.xadd key .auto pair) = ok retained ⟨1000, 6⟩ := rfl
example : step 3 retained (.xadd key (.milliseconds 1000) pair) = ok retained ⟨1000, 6⟩ := rfl
example : step 3 retained (.xadd key (.milliseconds 999) pair) =
    (.error .streamIDNotIncreasing, retained) := rfl

-- `<ms>-*` with a later, equal and earlier milliseconds part, and an exhausted sequence.
example : step 0 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 8) pair) = ok (at_ ⟨7, 3⟩) ⟨8, 0⟩ := rfl
example : step 0 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 7) pair) = ok (at_ ⟨7, 3⟩) ⟨7, 4⟩ := rfl
example : step 0 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 6) pair) =
    (.error .streamIDNotIncreasing, at_ ⟨7, 3⟩) := rfl
example : step 0 (at_ ⟨7, max⟩) (.xadd key (.milliseconds 7) pair) =
    (.error .streamIDNotIncreasing, at_ ⟨7, max⟩) := rfl

-- The last ID below `ID.max` is still available. Once `ID.max` is reached, the exhausted
-- error comes before any derivation.
example : step 0 (at_ ⟨max, max - 1⟩) (.xadd key .auto pair) =
    ok (at_ ⟨max, max - 1⟩) ID.max := rfl
example : step 0 (at_ ⟨max, 0⟩) (.xadd key (.milliseconds max) pair) =
    ok (at_ ⟨max, 0⟩) ⟨max, 1⟩ := rfl
example : step 0 (at_ ID.max) (.xadd key .auto pair) =
    (.error .streamIDExhausted, at_ ID.max) := rfl
example : step 0 (at_ ID.max) (.xadd key (.milliseconds 0) pair [] true) =
    (.error .streamIDExhausted, at_ ID.max) := rfl

-- A timed schedule: the clock regresses between the second and third requests.
example :
    let (log, final) := run empty
      [(1, (5, .xadd key .auto pair)), (2, (5, .xadd key .auto pair)),
       (3, (4, .xadd key .auto pair)), (4, (4, .explicit (.xlen key))),
       (5, (4, .xadd key (.milliseconds 5) pair))]
    (log.map (·.resp), final key) =
      ([(.ok (ID.reply ⟨5, 0⟩) : Response), .ok (ID.reply ⟨5, 1⟩), .ok (ID.reply ⟨5, 2⟩), .ok (.integer 3),
        .ok (ID.reply ⟨5, 3⟩)],
       some (.stream ⟨[entry ⟨5, 0⟩, entry ⟨5, 1⟩, entry ⟨5, 2⟩, entry ⟨5, 3⟩], ⟨5, 3⟩⟩)) := rfl

end Silmaril.Servers.Redis.Data.Stream.Generated
