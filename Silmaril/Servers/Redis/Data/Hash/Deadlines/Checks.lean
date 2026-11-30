module

import Silmaril.Servers.Redis.Data.Hash.Deadlines.Thms

namespace Silmaril.Servers.Redis.Data.Hash.Deadlines

private def field : Bytes := [0, 255]
private def absent : Bytes := []
private def initial : Slot := .hash ⟨[(field, ⟨[42], none⟩)], by simp⟩
private def timed : Slot :=
  (step 1000 initial (.expire .relative .milliseconds 1 .always field [])).2

-- The same snapshot is used for every slot, and mutations feed later slots.
example : (step 1000 initial (.expire .relative .seconds 1 .nx field [absent, field])).1 =
    .ok (.array [.integer 1, .integer (-2), .integer 0]) := rfl

example : step 1000 initial (.expire .relative .milliseconds 0 .xx field [field]) =
    (.ok (.array [.integer 0, .integer 0]), initial) := rfl

example :
    let (reply, next) := step 1000 initial (.expire .relative .milliseconds 0 .always field [field])
    (reply, next.project) = (.ok (.array [.integer 2, .integer (-2)]), none) := rfl

-- An existing deadline at the snapshot still allows a read or persistence.
example : step 1001 timed (.hget field) = (.ok (.bulk [42]), timed) := rfl
example : (step 1001 timed (.ttl .relative .milliseconds field [field, absent])).1 =
    .ok (.array [.integer 0, .integer 0, .integer (-2)]) := rfl
example : (step 1000 timed (.ttl .relative .seconds field [])).1 = .ok (.array [.integer 1]) := rfl
example : (step 1000 timed (.ttl .absolute .seconds field [])).1 = .ok (.array [.integer 2]) := rfl
example : (step 1000 timed (.ttl .absolute .milliseconds field [])).1 =
    .ok (.array [.integer 1001]) := rfl
example : (step 1001 timed (.persist field [absent, field])).1 =
    .ok (.array [.integer 1, .integer (-2), .integer (-1)]) := rfl

-- Query and persist hide a stale field but leave its stored binding intact.
example : step 1002 timed (.ttl .absolute .milliseconds field []) =
    (.ok (.array [.integer (-2)]), timed) := rfl
example : step 1002 timed (.persist field [field]) =
    (.ok (.array [.integer (-2), .integer (-2)]), timed) := rfl
example :
    let (reply, next) := step 1002 timed (.hget field)
    (reply, next.project) = (.ok .null, none) := rfl

-- The listpack setter still finds an uncollected stale field.
example :
    let (reply, next) := step 1002 timed (.expire .absolute .milliseconds 2000 .xx field [])
    (reply, (step 1002 next (.hget field)).1) = (.ok (.array [.integer 1]), .ok (.bulk [42])) := rfl
example :
    let (reply, next) := step 1002 timed (.expire .absolute .milliseconds 1001 .always field [field])
    (reply, next.project) = (.ok (.array [.integer 2, .integer (-2)]), none) := rfl

example : step 1000 initial (.expire .relative .milliseconds maxDeadline .always field []) =
    (.error .integerOutOfRange, initial) := rfl

end Silmaril.Servers.Redis.Data.Hash.Deadlines
