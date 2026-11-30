module

import Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Thms

namespace Silmaril.Servers.Redis.Data.Hash.CountedDeadlines

open Deadlines (Binding Slot)

private def now : Nat := 1000
private def a : Bytes := [0, 255]
private def b : Bytes := []
private def timed : Binding := ⟨[42], some ⟨now, by decide⟩⟩
private def initial : Slot := .hash ⟨[(a, timed)], by simp⟩

-- A stored deadline at equality still permits a read. A new deadline at
-- equality deletes, so the duplicate slot sees a miss and the key disappears.
example :
    let (reply, next) := step now initial (.hgetex (.pxat ⟨now, by decide⟩) a [a])
    (reply, next.project) = (.ok (.array [.bulk [42], .null]), none) := rfl

example :
    let (reply, next) := step now initial (.hgetex .persist a [a])
    (reply, next.get a) = (.ok (.array [.bulk [42], .bulk [42]]), some ⟨[42], none⟩) := rfl

-- A rejected FXX can remove a stale field. An earlier miss short-circuits.
example :
    let (reply, next) := step (now + 1) initial (.hsetex .fxx .keepTTL (a, [1]) [(b, [2])])
    (reply, next.project) = (.ok (.integer 0), none) := rfl

example :
    let (reply, next) := step (now + 1) initial (.hsetex .fxx .keepTTL (b, [2]) [(a, [1])])
    (reply, next.get a) = (.ok (.integer 0), some timed) := rfl

example :
    let (reply, next) := step (now + 1) initial (.hsetex .unconditional .keepTTL (a, [1]) [])
    (reply, next.get a) = (.ok (.integer 1), some { timed with value := [1] }) := rfl

end Silmaril.Servers.Redis.Data.Hash.CountedDeadlines
