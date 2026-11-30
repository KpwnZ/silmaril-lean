module

import Silmaril.Servers.Redis.Data.Arrays.Thms

namespace Silmaril.Servers.Redis.Data.Arrays

private def key : Key := [0, 255]
private def missing : Store := Store.empty
private def wrong : Store := Store.empty.setString key [3]
private def sparse : Store := Store.empty.write key (some (.array ⟨[(2, [0]), (5, [])]⟩))
private def maxIndex : Int := 18446744073709551614

example : parseIndex maxIndex = .ok 18446744073709551614 := rfl
example : parseIndex (maxIndex + 1) = .error .invalidIndex := rfl
example : parseIndex (maxIndex + 2) = .error .invalidIndex := rfl
example : parseIndex (-9223372036854775808) = .error .invalidIndex := rfl
example : parseIndex (-9223372036854775809) = .ok 9223372036854775807 := rfl
example : parseIndex (-18446744073709551615) = .ok 1 := rfl
example : parseIndex (-18446744073709551616) = .error .invalidIndex := rfl

example : step missing (.arget key 5) = (.ok .null, missing) := rfl
example : step missing (.armget key 5 [5, 0]) = (.ok (.array [.null, .null, .null]), missing) := rfl
example : step missing (.argetrange key 6 5) = (.ok (.array [.null, .null]), missing) := rfl
example : step sparse (.armget key 5 [4, 5]) = (.ok (.array [.bulk [], .null, .bulk []]), sparse) := rfl
example : step sparse (.argetrange key 5 2) =
    (.ok (.array [.bulk [], .null, .null, .bulk [0]]), sparse) := rfl

example : checkRangeLength 999999 0 = .ok 1000000 := rfl
example : step missing (.argetrange key 1000000 0) = (.error .rangeTooLarge, missing) := rfl
example : step wrong (.argetrange key 0 1000000) = (.error .wrongType, wrong) := rfl
example : step wrong (.argetrange key 0 (-1)) = (.error .invalidIndex, wrong) := rfl
example : step wrong (.arget key (-1)) = (.error .wrongType, wrong) := rfl
example : step wrong (.armget key (-1) []) = (.error .wrongType, wrong) := rfl
example : step wrong (.arset key (-1) [] []) = (.error .invalidIndex, wrong) := rfl
example : step wrong (.arset key maxIndex [] [[]]) = (.error .indexOverflow, wrong) := rfl
example : step wrong (.armset key 0 [] [(-1, [])]) = (.error .invalidIndex, wrong) := rfl
example : step wrong (.ardel key 0 [-1]) = (.error .invalidIndex, wrong) := rfl
example : step wrong (.ardelrange key 0 0 [(1, -1)]) = (.error .invalidIndex, wrong) := rfl

example : step sparse (.arlen key) = (.ok (.integer 6), sparse) := rfl
example : step sparse (.arcount key) = (.ok (.integer 2), sparse) := rfl
example : step missing (.arcount key) = (.ok (.integer 0), missing) := rfl
example : atomic sparse (.arcount key) (.ok (.integer 2)) sparse := rfl

example :
    let (reply, next) := step missing (.arset key maxIndex [1] [])
    (reply, (step next (.arlen key)).1, (step next (.arget key maxIndex)).1) =
      (.ok (.integer 1), .ok (.integer 18446744073709551615), .ok (.bulk [1])) := rfl

example :
    let (reply, next) := step sparse (.arset key 4 [1] [[2], [3]])
    (reply, next key) = (.ok (.integer 2), some (.array ⟨[(2, [0]), (4, [1]), (5, [2]), (6, [3])]⟩)) := rfl

example :
    let (reply, next) := step sparse (.armset key 1 [1] [(5, [7]), (1, [2])])
    (reply, next key) = (.ok (.integer 1), some (.array ⟨[(1, [2]), (2, [0]), (5, [7])]⟩)) := rfl

example : step sparse (.armset key 1 [1] [(-1, [])]) = (.error .invalidIndex, sparse) := rfl
example : step sparse (.ardel key 2 [-1]) = (.error .invalidIndex, sparse) := rfl
example : step sparse (.ardelrange key 0 5 [(1, -1)]) = (.error .invalidIndex, sparse) := rfl
example : step missing (.ardel key 0 []) = (.ok (.integer 0), missing) := rfl

example :
    let (reply, next) := step sparse (.ardel key 5 [5, 4])
    (reply, (step next (.arlen key)).1, next key) =
      (.ok (.integer 1), .ok (.integer 3), some (.array ⟨[(2, [0])]⟩)) := rfl

example :
    let (reply, next) := step sparse (.ardel key 5 [2, 2])
    (reply, next key) = (.ok (.integer 2), none) := rfl

example :
    let (reply, next) := step sparse (.ardelrange key maxIndex 2 [(2, 5), (0, 2)])
    (reply, next key) = (.ok (.integer 2), none) := rfl

-- The baseline handlers share array keys with the existing string and list handlers.
example : Data.step Limits.default sparse (.get key) = (.error .wrongType, sparse) := rfl
example : Data.step Limits.default sparse (.lpop key) = (.error .wrongType, sparse) := rfl
example : Data.step Limits.default sparse (.lpush key [] []) = (.error .wrongType, sparse) := rfl
example : Data.step Limits.default sparse (.mget key []) = (.ok (.array [.null]), sparse) := rfl

end Silmaril.Servers.Redis.Data.Arrays
