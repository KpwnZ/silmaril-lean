module

import Silmaril.Servers.Redis.Data.Bitmaps.Thms
import all Silmaril.Servers.Redis.Data.Bitmaps.Defs

namespace Silmaril.Servers.Redis.Data.Bitmaps

private def key : Key := [0, 255]
private def other : Key := []
private def missing : Key := [42]
private def limits : Limits := Limits.default
private def sample : Store := Store.empty.setString key [129, 240]
private def wrongType : Store := sample.write other (some (.list [7] []))

example : step limits sample (.getbit key 0) = (.ok (.integer 1), sample) := rfl
example : step limits sample (.getbit key 1) = (.ok (.integer 0), sample) := rfl
example : step limits sample (.getbit key 7) = (.ok (.integer 1), sample) := rfl
example : step limits sample (.getbit key 16) = (.ok (.integer 0), sample) := rfl

example : step limits sample (.setbit key 7 0) =
    (.ok (.integer 1), sample.setString key [128, 240]) := rfl

example : atomic limits sample (.setbit key 7 0) (.ok (.integer 1))
    (sample.setString key [128, 240]) := rfl

example : step limits Store.empty (.setbit key 17 0) =
    (.ok (.integer 0), Store.empty.setString key [0, 0, 0]) := rfl

example : step limits sample (.setbit key 23 1) =
    (.ok (.integer 0), sample.setString key [129, 240, 1]) := rfl

-- A synthetic limit checks the inclusive last bit and the first rejected byte.
example : step ⟨1⟩ sample (.setbit key 7 0) =
    (.ok (.integer 1), sample.setString key [128, 240]) := rfl
example : step ⟨1⟩ sample (.getbit key 8) = (.error .offsetOutOfRange, sample) := rfl
example : step ⟨1⟩ wrongType (.setbit other 8 2) =
    (.error .offsetOutOfRange, wrongType) := rfl
example : step limits wrongType (.setbit other 0 2) =
    (.error .invalidBitValue, wrongType) := rfl
example : step limits wrongType (.setbit other 0 1) =
    (.error .wrongType, wrongType) := rfl
example : step limits sample (.getbit key 9223372036854775808) =
    (.error .offsetOutOfRange, sample) := rfl

example : step limits sample (.bitcount key none) = (.ok (.integer 6), sample) := rfl
example : step limits sample (.bitcount key (some ⟨-2, -2, .byte⟩)) =
    (.ok (.integer 2), sample) := rfl
example : step limits sample (.bitcount key (some ⟨7, 9, .bit⟩)) =
    (.ok (.integer 3), sample) := rfl
example : step limits sample (.bitcount key (some ⟨-100, -101, .bit⟩)) =
    (.ok (.integer 0), sample) := rfl
example : step limits wrongType (.bitcount other (some ⟨0, 9223372036854775808, .bit⟩)) =
    (.error .invalidInteger, wrongType) := rfl

private def full : Store := Store.empty.setString key [255, 255]
private def empty : Store := Store.empty.setString key []

example : step limits full (.bitpos key 0 (.from 1)) = (.ok (.integer 16), full) := rfl
example : step limits full (.bitpos key 0 (.from 2)) = (.ok (.integer (-1)), full) := rfl
example : step limits full (.bitpos key 0 (.bounded ⟨1, 100, .byte⟩)) =
    (.ok (.integer (-1)), full) := rfl
example : step limits sample (.bitpos key 0 (.bounded ⟨7, 11, .bit⟩)) =
    (.ok (.integer (-1)), sample) := rfl
example : step limits sample (.bitpos key 0 (.bounded ⟨7, 12, .bit⟩)) =
    (.ok (.integer 12), sample) := rfl
example : step limits sample (.bitpos key 1 (.bounded ⟨-100, -101, .bit⟩)) =
    (.ok (.integer 0), sample) := rfl
example : step limits empty (.bitpos key 0 .whole) = (.ok (.integer (-1)), empty) := rfl
example : step limits empty (.bitpos missing 0 (.bounded ⟨99, 0, .byte⟩)) =
    (.ok (.integer 0), empty) := rfl
example : step limits wrongType (.bitpos other 9223372036854775808 .whole) =
    (.error .invalidInteger, wrongType) := rfl

private def sources : Store := sample.setString other [3]

example : step limits sources (.bitop .and key key [other, missing]) =
    (.ok (.integer 2), sources.setString key [0, 0]) := rfl
example : step limits sources (.bitop .or key key [other, missing]) =
    (.ok (.integer 2), sources.setString key [131, 240]) := rfl
example : step limits sources (.bitop .xor other key [other, key]) =
    (.ok (.integer 2), sources.setString other [3, 0]) := rfl
example : step limits sources (.bitop .not key key []) =
    (.ok (.integer 2), sources.setString key [126, 15]) := rfl
example : step limits sources (.bitop .diff key key [other]) =
    (.ok (.integer 2), sources.setString key [128, 240]) := rfl
example : step limits sources (.bitop .diff1 key other [key]) =
    (.ok (.integer 2), sources.setString key [128, 240]) := rfl
example : step limits sources (.bitop .andor key key [other, missing]) =
    (.ok (.integer 2), sources.setString key [1, 0]) := rfl
example : step limits sources (.bitop .one key key [other, key, key]) =
    (.ok (.integer 2), sources.setString key [2, 0]) := rfl
example : step ⟨1⟩ wrongType (.bitop .or other key []) =
    (.ok (.integer 2), wrongType.setString other [129, 240]) := rfl
example : step limits wrongType (.bitop .or other key [other]) =
    (.error .wrongType, wrongType) := rfl
example : step limits wrongType (.bitop .not key other [missing]) =
    (.error .invalidBitOpSourceCount, wrongType) := rfl
example : step limits wrongType (.bitop .or other missing []) =
    (.ok (.integer 0), wrongType.write other none) := rfl
example : step limits empty (.bitop .not key key []) =
    (.ok (.integer 0), empty.write key none) := rfl

private def hashStore : Store :=
  sample.write other (some (.hash ⟨[([1], [2])], by decide, by decide⟩))

example : step limits hashStore (.setbit other 0 1) = (.error .wrongType, hashStore) := rfl
example : step limits hashStore (.bitop .or other key [other]) =
    (.error .wrongType, hashStore) := rfl
example : step limits hashStore (.bitop .or other key []) =
    (.ok (.integer 2), hashStore.setString other [129, 240]) := rfl
example : step limits hashStore (.bitop .or other missing []) =
    (.ok (.integer 0), hashStore.write other none) := rfl

end Silmaril.Servers.Redis.Data.Bitmaps
