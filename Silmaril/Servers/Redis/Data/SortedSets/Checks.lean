module

import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Init.Data.List.Sort.Basic
import all Silmaril.Servers.State.Defs

namespace Silmaril.Servers.Redis.Data.SortedSets

private def key : Key := [0, 255]
private def other : Key := [255]
private def zero : Score := ⟨0, by decide, by decide⟩
private def one : Score := ⟨0x3ff0000000000000, by decide, by decide⟩
private def two : Score := ⟨0x4000000000000000, by decide, by decide⟩
private def minScore : Score := ⟨0xfff0000000000000, by decide, by decide⟩
private def maxScore : Score := ⟨0x7ff0000000000000, by decide, by decide⟩
private def nan : UInt64 := 0x7ff8000000000000
private def negativeZero : UInt64 := 0x8000000000000000
private def base : Store := Store.empty.setString other [42]
private def populated : Store := (step base (.zadd key {} (one.bits, [255])
  [(one.bits, [0, 255]), (one.bits, [0]), (minScore.bits, []), (maxScore.bits, [2])])).2

example : Score.ofBits? negativeZero = some zero := rfl
example : Score.ofBits? nan = none := rfl
example : Score.ofBits? 0xfff0000000000001 = none := rfl
example : minScore.add? maxScore = none := rfl
example : one.add? one = some two := rfl

example : atomic base (.zadd key {xx := true} (one.bits, []) []) (.ok (.integer 0)) base := rfl

example : step base (.zadd key {} (one.bits, []) [(nan, [1])]) =
    (.error .invalidScore, base) := rfl

example : step base (.zadd other {nx := true, xx := true, gt := true} (nan, []) []) =
    (.error .zaddNXAndXX, base) := rfl

example : step base (.zadd other {incr := true} (nan, []) [(one.bits, [1])]) =
    (.error .zaddIncrArity, base) := rfl

example : step base (.zadd other {} (nan, []) []) = (.error .invalidScore, base) := rfl
example : step base (.zadd other {} (one.bits, []) []) = (.error .wrongType, base) := rfl

example :
    let (reply, next) := step base (.zadd key {ch := true} (one.bits, [])
      [(two.bits, []), (two.bits, []), (one.bits, [])])
    (reply, (step next (.zscore key [])).1, next other) =
      (.ok (.integer 3), .ok (.score one), some (.string [42])) := rfl

example : step populated (.zadd key {gt := true, xx := true, ch := true} (one.bits, [255])
    [(two.bits, [10]), (one.bits, [2])]) = (.ok (.integer 0), populated) := rfl

example : step populated (.zadd key {incr := true, nx := true} (minScore.bits, [2]) []) =
    (.ok .null, populated) := rfl

example : step populated (.zadd key {incr := true, gt := true} (minScore.bits, [2]) []) =
    (.error .nanScoreResult, populated) := rfl

example : step populated (.zadd key {incr := true, ch := true} (0, [255]) []) =
    (.ok (.score one), populated) := rfl

example :
    let (reply, next) := step populated (.zadd key {incr := true, gt := true} (one.bits, [255]) [])
    (reply, (step next (.zscore key [255])).1) = (.ok (.score two), .ok (.score two)) := rfl

example :
    let next := (step base (.zadd key {} (negativeZero, []) [])).2
    step next (.zadd key {ch := true} (0, []) []) = (.ok (.integer 0), next) := rfl

example : step populated (.zmscore key [255] [[1], [], [255]]) =
    (.ok (.array [.score one, .null, .score minScore, .score one]), populated) := rfl

example : step populated (.zcard key) = (.ok (.integer 5), populated) := rfl
example : step base (.zcard key) = (.ok (.integer 0), base) := rfl

example : step populated (.zrank key [0, 255] true) =
    (.ok (.array [.integer 2, .score one]), populated) := rfl

example : step populated (.zrank key [0, 255] false) = (.ok (.integer 2), populated) := rfl
example : step populated (.zrevrank key [255] true) =
    (.ok (.array [.integer 1, .score one]), populated) := rfl
example : step populated (.zrevrank key [255] false) = (.ok (.integer 1), populated) := rfl

example : step base (.zrank key [7] false) = (.ok .null, base) := rfl
example : step base (.zrank key [7] true) = (.ok .nullArray, base) := rfl
example : step base (.zrevrank key [7] false) = (.ok .null, base) := rfl
example : step base (.zrevrank key [7] true) = (.ok .nullArray, base) := rfl

example : step populated (.zrank key [7] false) = (.ok .null, populated) := rfl
example : step populated (.zrank key [7] true) = (.ok .nullArray, populated) := rfl
example : step populated (.zrevrank key [7] false) = (.ok .null, populated) := rfl
example : step populated (.zrevrank key [7] true) = (.ok .nullArray, populated) := rfl

example : step populated (.zcount key ⟨minScore, true⟩ ⟨maxScore, true⟩) =
    (.ok (.integer 3), populated) := rfl

example : step populated (.zcount key ⟨one, true⟩ ⟨one, false⟩) =
    (.ok (.integer 0), populated) := rfl

example : step populated (.zrange key (.rank (-20) (-2)) false false) =
    (.ok (.array [.bulk [], .bulk [0], .bulk [0, 255], .bulk [255]]), populated) := by cbv

example : step populated (.zrange key (.rank 0 (-20)) false false) =
    (.ok (.array []), populated) := by cbv

example : step base (.zrange other (.rank 0 (2 ^ 63)) false false) =
    (.error .invalidInteger, base) := rfl

example : step populated (.zrange key (.score ⟨maxScore, true⟩ ⟨one, false⟩) true true) =
    (.ok (.array [.array [.bulk [255], .score one], .array [.bulk [0, 255], .score one],
      .array [.bulk [0], .score one]]), populated) := by cbv

example :
    let (reply, next) := step populated (.zrem key [] [[], [1], [0], [0, 255], [255], [2]])
    (reply, next key, next other) = (.ok (.integer 5), none, some (.string [42])) := rfl

example : Data.step Limits.default populated (.get key) = (.error .wrongType, populated) := rfl
example : Data.step Limits.default populated (.lpop key) = (.error .wrongType, populated) := rfl
example : (Data.step Limits.default populated (.set key [1])).2 key = some (.string [1]) := rfl

end Silmaril.Servers.Redis.Data.SortedSets
