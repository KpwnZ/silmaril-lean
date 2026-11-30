module

import all Silmaril.Servers.Redis.Data.Keyspace.Defs

namespace Silmaril.Servers.Redis.Data.Keyspace

private def a : Key := [0, 255]
private def b : Key := []
private def missing : Key := [0]
private def value : Value := .list [] [[255]]
private def store : Store := (Store.empty.write a (some value)).setString b []

example : step store (.exists a [missing, b, a, missing]) = (.ok (.integer 3), store) := rfl
example : step store (.touch a [missing, b, a, missing]) = (.ok (.integer 3), store) := rfl
example : step store (.type missing) = (.ok (.status "none"), store) := rfl

example (bytes : Bytes) :
    let strings := store.setString a bytes
    step strings (.type a) = (.ok (.status "string"), strings) := rfl

example (head : Bytes) (tail : List Bytes) :
    let lists := store.write a (some (.list head tail))
    step lists (.type a) = (.ok (.status "list"), lists) := rfl

example (hash : HashValue) :
    let hashes := store.write a (some (.hash hash))
    step hashes (.type a) = (.ok (.status "hash"), hashes) := rfl

example (members : SetMembers) :
    let sets := store.write a (some (.memberSet members))
    step sets (.type a) = (.ok (.status "set"), sets) := rfl

example (members : SortedSets.SortedSet) :
    let sortedSets := store.write a (some (.sortedSet members))
    step sortedSets (.type a) = (.ok (.status "zset"), sortedSets) := rfl

example (array : SparseArray) :
    let arrays := store.write a (some (.array array))
    step arrays (.type a) = (.ok (.status "array"), arrays) := rfl

example (stream : Stream.Value) :
    let streams := store.write a (some (.stream stream))
    step streams (.type a) = (.ok (.status "stream"), streams) := rfl

example :
    let streams := store.write a (some (.stream ⟨[], ⟨1, 7⟩⟩))
    step streams (.type a) = (.ok (.status "stream"), streams) := rfl

example : step store (.rename missing missing) = (.error .noSuchKey, store) := rfl
example : step store (.renamenx missing missing) = (.error .noSuchKey, store) := rfl
example : step store (.renamenx missing a) = (.error .noSuchKey, store) := rfl
example : step store (.rename a a) = (.ok .ok, store) := rfl
example : step store (.renamenx a a) = (.ok (.integer 0), store) := rfl
example : step store (.renamenx a b) = (.ok (.integer 0), store) := rfl
example : step store (.renamenx a missing) =
    (.ok (.integer 1), (store.write a none).write missing (some value)) := rfl
example : step store (.rename a b) =
    (.ok .ok, (store.write a none).write b (some value)) := rfl

example : step store (.copy missing missing false) = (.error .sameObject, store) := rfl
example : step store (.copy a a true) = (.error .sameObject, store) := rfl
example : step store (.copy missing b true) = (.ok (.integer 0), store) := rfl
example : step store (.copy a b false) = (.ok (.integer 0), store) := rfl
example : step store (.copy a b true) = (.ok (.integer 1), store.write b (some value)) := rfl
example : step store (.copy a missing false) =
    (.ok (.integer 1), store.write missing (some value)) := rfl

example :
    let (reply, next) := step store (.unlink a [missing, a, b, b])
    (reply, next a, next b, next missing) = (.ok (.integer 2), none, none, none) := rfl

end Silmaril.Servers.Redis.Data.Keyspace
