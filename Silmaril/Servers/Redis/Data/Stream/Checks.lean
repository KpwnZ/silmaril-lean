module

import Silmaril.Servers.Redis.Data.Stream.Thms
import Silmaril.Servers.Redis.Data.Arrays.Defs

namespace Silmaril.Servers.Redis.Data.Stream

private def key : Key := [0, 255]
private def first : Entry := ⟨⟨0, 1⟩, ([], [0]), [([], [255]), ([13], [])]⟩
private def second : Entry := ⟨⟨0, ID.maxComponent⟩, ([1], [2]), []⟩
private def third : Entry := ⟨⟨1, 0⟩, ([1], [3]), []⟩
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [123]
private def stored (value : Value) : Store := empty.write key (some (.stream value))
private def live : Store := stored ⟨[first, second, third], third.id⟩
private def retained : Store := stored ⟨[], third.id⟩
private def exhausted : Store := stored ⟨[], ID.max⟩

example : compare second.id third.id = .lt := rfl

example : step empty (.xadd key first) =
    (.ok first.id.reply, stored ⟨[first], first.id⟩) := rfl

example : step empty (.xadd key first true) = (.ok .null, empty) := rfl

example : step strings (.xadd key { first with id := .min } true) =
    (.error .streamZeroID, strings) := rfl

example : step strings (.xadd key first true) = (.error .wrongType, strings) := rfl

example : step retained (.xadd key third true) = (.error .streamIDNotIncreasing, retained) := rfl

example :
    let entry := { first with id := ID.max }
    let (reply, next) := step retained (.xadd key entry true)
    (reply, next key) = (.ok ID.max.reply, some (.stream ⟨[entry], ID.max⟩)) := rfl

example : step exhausted (.xadd key third) = (.error .streamIDExhausted, exhausted) := rfl

example : step live (.xlen key) = (.ok (.integer 3), live) := rfl

example : step retained (.xlen key) = (.ok (.integer 0), retained) := rfl

example : step live (.xrange key .minimum (.milliseconds 0) (some 1)) =
    (.ok (.array [.array [first.id.reply,
      .array [.bulk [], .bulk [0], .bulk [], .bulk [255], .bulk [13], .bulk []]]]), live) := rfl

example : step live (.xrange key (.id first.id true) (.id third.id true)) =
    (.ok (.array [second.reply]), live) := rfl

example : step live (.xrevrange key (.milliseconds 0) .minimum (some 2)) =
    (.ok (.array [second.reply, first.reply]), live) := rfl

example : step live (.xrevrange key (.id first.id) (.id third.id)) =
    (.ok (.array []), live) := rfl

example : step live (.xrange key .minimum .maximum (some 0)) = (.ok .nullArray, live) := rfl

example : step retained (.xrevrange key .maximum .minimum (some (-1))) =
    (.ok .nullArray, retained) := rfl

example : step empty (.xrange key .minimum .maximum (some 0)) = (.ok (.array []), empty) := rfl

example : step strings (.xrange key .minimum .maximum (some 0)) =
    (.error .wrongType, strings) := rfl

example : step strings (.xrevrange key (.id .min true) (.id .max true)) =
    (.error .streamInvalidStart, strings) := rfl

example : step empty (.xrange key .minimum (.id .min true)) =
    (.error .streamInvalidEnd, empty) := rfl

example : step strings (.xrange key .minimum .maximum (some (2 ^ 63))) =
    (.error .invalidInteger, strings) := rfl

example :
    let (reply, next) := step live (.xdel key third.id [third.id, first.id, .min, second.id])
    (reply, next key) = (.ok (.integer 3), some (.stream ⟨[], third.id⟩)) := rfl

example : step retained (.xdel key third.id []) = (.ok (.integer 0), retained) := rfl

example : Data.step Limits.default live (.get key) = (.error .wrongType, live) := rfl

example : Data.step Limits.default live (.mget key [key]) = (.ok (.array [.null, .null]), live) :=
  rfl

example : Data.step Limits.default live (.lpop key) = (.error .wrongType, live) := rfl

example : (Data.step Limits.default live (.set key [])).2 key = some (.string []) := rfl

example : (Data.step Limits.default retained (.del key [key])).1 = .ok (.integer 1) := rfl

private def rejectsOtherType (value : Data.Value) : Prop :=
  let store := empty.write key (some value)
  step store (.xadd key first true) = (.error .wrongType, store) ∧
  step store (.xlen key) = (.error .wrongType, store) ∧
  step store (.xrange key .minimum .maximum (some 0)) = (.error .wrongType, store) ∧
  step store (.xrevrange key .maximum .minimum) = (.error .wrongType, store) ∧
  step store (.xdel key first.id []) = (.error .wrongType, store)

example : rejectsOtherType (.hash ⟨[([], [])], by decide, by decide⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : rejectsOtherType (.memberSet ⟨[[]], by decide, by decide⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : rejectsOtherType (.sortedSet ⟨[⟨[], ⟨0, by decide, by decide⟩⟩], by decide, by decide⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : rejectsOtherType (.array ⟨[(2, []), (4, [255])]⟩) := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : Arrays.step retained (.arget key 0) = (.error .wrongType, retained) := rfl

example : Arrays.step retained (.arset key 0 [] []) = (.error .wrongType, retained) := rfl

end Silmaril.Servers.Redis.Data.Stream
