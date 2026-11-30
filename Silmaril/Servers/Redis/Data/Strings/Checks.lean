module

import all Init.Data.Repr
import all Silmaril.Servers.Redis.Data.Strings.Defs
import Silmaril.Servers.Redis.Data.Strings.Thms

namespace Silmaril.Servers.Redis.Data.Strings

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def key : Key := [0, 255]
private def other : Key := []
private def empty : Store := Store.empty
private def lists : Store := empty.write key (some (.list [] [[255]]))
private def hashes : Store := empty.write key (some (.hash ⟨[([], [255])], by simp, by simp⟩))
private def binary : Bytes := [0, 255, 13, 10]
private def words : Store := empty.setString key binary
private def minText : Bytes := bytes "-9223372036854775808"
private def maxText : Bytes := bytes "9223372036854775807"

example : step empty (.getdel key) = (.ok .null, empty) := rfl
example : step words (.getdel key) = (.ok (.bulk binary), words.write key none) := rfl
example : step lists (.getdel key) = (.error .wrongType, lists) := rfl
example : step words (.getex key) = (.ok (.bulk binary), words) := rfl
example : step lists (.getset key []) = (.error .wrongType, lists) := rfl
example : step empty (.getset key []) = (.ok .null, empty.setString key []) := rfl
example :
    let store := empty.setString key []
    step store (.getset key binary) = (.ok (.bulk []), store.setString key binary) := rfl

example : step lists (.setnx key binary) = (.ok (.integer 0), lists) := rfl
example : step lists (.msetnx other [1] [(key, [])]) = (.ok (.integer 0), lists) := rfl
example : step empty (.msetnx key [1] [(other, [2]), (key, [])]) =
    (.ok (.integer 1), ((empty.setString key [1]).setString other [2]).setString key []) := rfl

example : step hashes (.getdel key) = (.error .wrongType, hashes) := rfl
example : step hashes (.setnx key binary) = (.ok (.integer 0), hashes) := rfl
example : step hashes (.msetnx other [1] [(key, [])]) = (.ok (.integer 0), hashes) := rfl
example : step hashes (.set key [] (.condition .xx)) = (.ok .ok, hashes.setString key []) := rfl
example : step hashes (.set key [] (.get (some .nx))) = (.error .wrongType, hashes) := rfl
example : step hashes (.set key [] (.condition (.ifne []))) = (.error .wrongType, hashes) := rfl

example : step lists (.set key [] (.condition .nx)) = (.ok .null, lists) := rfl
example : step lists (.set key [] (.condition .xx)) = (.ok .ok, lists.setString key []) := rfl
example : step lists (.set key [] (.get (some .nx))) = (.error .wrongType, lists) := rfl
example : step empty (.set key binary (.get (some .nx))) = (.ok .null, words) := rfl
example : step empty (.set key binary (.get (some .xx))) = (.ok .null, empty) := rfl
example : step words (.set key [] (.get (some .nx))) = (.ok (.bulk binary), words) := rfl
example : step words (.set key [] (.get (some .xx))) =
    (.ok (.bulk binary), words.setString key []) := rfl
example : step empty (.set key binary (.condition (.ifeq []))) = (.ok .null, empty) := rfl
example : step empty (.set key binary (.condition (.ifne []))) = (.ok .ok, words) := rfl
example : step lists (.set key binary (.condition (.ifeq []))) = (.error .wrongType, lists) := rfl
example : step words (.set key [] (.get (some (.ifeq [0, 255, 13])))) =
    (.ok (.bulk binary), words) := rfl
example : step words (.set key [] (.get (some (.ifeq binary)))) =
    (.ok (.bulk binary), words.setString key []) := rfl

example : step words (.substr key (bytes "-3") (bytes "-2")) = (.ok (.bulk [255, 13]), words) := rfl
example : step words (.substr key minText maxText) = (.ok (.bulk binary), words) := rfl
example : step empty (.substr key (bytes "0") (bytes "-1")) = (.ok (.bulk []), empty) := rfl
example : step lists (.substr key (bytes "0") (bytes "-0")) = (.error .invalidInteger, lists) := rfl

example : parseInt64 minText = .ok (-9223372036854775808) := rfl
example : parseInt64 maxText = .ok 9223372036854775807 := rfl
example : ([[], [0x31, 0], [255]] ++
      ["+1", "01", "-0", "-01", " 1", "1 ", "1.0", "9223372036854775808",
        "-9223372036854775809", "999999999999999999999"].map bytes).map parseInt64 =
    List.replicate 13 (.error .invalidInteger) := rfl

example : step empty (.incr key) = (.ok (.integer 1), empty.setString key (bytes "1")) := rfl
example : step empty (.decr key) = (.ok (.integer (-1)), empty.setString key (bytes "-1")) := rfl
example : step empty (.incrby key minText) =
    (.ok (.integer (-9223372036854775808)), empty.setString key minText) := rfl
example : step empty (.decrby key (bytes "0")) =
    (.ok (.integer 0), empty.setString key (bytes "0")) := rfl
example : step (empty.setString key (bytes "1")) (.decrby key minText) =
    (.error .decrementOverflow, empty.setString key (bytes "1")) := rfl
example : step lists (.decrby key minText) = (.error .decrementOverflow, lists) := rfl
example : step lists (.incrby key (bytes "+1")) = (.error .invalidInteger, lists) := rfl
example : step lists (.incrby key (bytes "1")) = (.error .wrongType, lists) := rfl
example : step hashes (.incrby key (bytes "+1")) = (.error .invalidInteger, hashes) := rfl
example : step hashes (.incrby key (bytes "1")) = (.error .wrongType, hashes) := rfl
example : step (empty.setString key maxText) (.incr key) =
    (.error .incrementOverflow, empty.setString key maxText) := rfl
example : step (empty.setString key minText) (.decr key) =
    (.error .incrementOverflow, empty.setString key minText) := rfl

example : atomic words (.getdel key) (.ok (.bulk binary)) (words.write key none) := rfl

end Silmaril.Servers.Redis.Data.Strings
