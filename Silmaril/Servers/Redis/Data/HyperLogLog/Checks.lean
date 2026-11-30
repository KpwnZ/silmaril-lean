module

import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs

namespace Silmaril.Servers.Redis.Data.HyperLogLog

private def key : Key := [0, 255]
private def add (store : Store) (elements : List Bytes) :=
  step Limits.default 3000 store (.inr (.pfadd key elements))

private def header : Bytes := [72, 89, 76, 76, 1] ++ List.replicate 11 0
private def invalidated : Bytes := header.set 15 128

example : registerUpdate [] = (5938, 2) := rfl
example : registerUpdate [0, 255, 13, 10] = (12039, 1) := rfl
example : registerUpdate [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = (6443, 1) := rfl
example : registerUpdate [34, 149, 231, 118, 220, 21, 202, 63] = (16383, 51) := rfl

example : atomic Limits.default 3000 Store.empty (.inr (.pfadd key [])) (.ok (.integer 1))
    (Store.empty.setString key (invalidated ++ [127, 255])) := rfl

example : add Store.empty [[0, 255, 13, 10]] =
    some (.ok (.integer 1), Store.empty.setString key (invalidated ++ [111, 6, 128, 80, 247])) := rfl

private def cached : Store :=
  Store.empty.setString key ((header.set 8 1) ++ [87, 49, 132, 104, 204])

example : add cached [[], [91, 108, 137, 134, 38, 45, 172, 76]] =
    some (.ok (.integer 0), cached) := rfl

example : add cached [[213, 34, 187, 136, 237, 189, 64, 76]] =
    some (.ok (.integer 1),
      cached.setString key ((invalidated.set 8 1) ++ [87, 49, 136, 104, 204])) := rfl

example : step Limits.default 3000 cached (.inl (.get key)) =
    some (.ok (.bulk ((header.set 8 1) ++ [87, 49, 132, 104, 204])), cached) := rfl

private def badString : Store := Store.empty.setString key [255, 0]
private def list : Store := Store.empty.write key (some (.list [0] []))
private def hashStore : Store :=
  Store.empty.write key (some (.hash ⟨[([13], [0, 255])], by decide, by simp⟩))

example : add badString [] = some (.error .invalidHyperLogLogString, badString) := rfl
example : add list [[1]] = some (.error .wrongType, list) := rfl
example : add hashStore [] = some (.error .wrongType, hashStore) := rfl
example : add hashStore [[1]] = some (.error .wrongType, hashStore) := rfl

private def truncated : Store := Store.empty.setString key (header ++ [127])
private def underfilled : Store := Store.empty.setString key (header ++ [0])
private def overflow : Store := Store.empty.setString key (header ++ [127, 255, 0])

example : add truncated [[]] = none := rfl
example : add underfilled [[]] = none := rfl
example : add overflow [[]] = none := rfl
example : add truncated [] = some (.ok (.integer 0), truncated) := rfl

private def rank1AtStart : Bytes := [10, 18, 190, 195, 181, 95, 104, 53]

-- The new sparse string fits exactly at 19 bytes, including the header.
example : raise 19 (.sparse [.extendedZero 16384]) rank1AtStart =
    some (true, .sparse [.value 1 1, .extendedZero 16383]) := rfl

-- A dense update can straddle bytes or end exactly at the payload boundary.
example : denseRaise #[63, 240] 1 51 = some #[255, 252] := rfl
example : denseRaise #[0, 0, 3] 3 51 = some #[0, 0, 207] := rfl

end Silmaril.Servers.Redis.Data.HyperLogLog
