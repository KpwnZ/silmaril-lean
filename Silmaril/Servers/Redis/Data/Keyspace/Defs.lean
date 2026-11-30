module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Keyspace

/-- Decoded keyspace commands. COPY receives the normalized REPLACE flag after
option admission and uses the current database for both keys. -/
inductive Command where
  | exists (key : Key) (more : List Key)
  | type (key : Key)
  | rename (source destination : Key)
  | renamenx (source destination : Key)
  | copy (source destination : Key) (replace : Bool)
  | unlink (key : Key) (more : List Key)
  | touch (key : Key) (more : List Key)
  deriving DecidableEq, Repr

private def typeName : Option Value → String
  | none => "none"
  | some (.string _) => "string"
  | some (.list ..) => "list"
  | some (.hash _) => "hash"
  | some (.memberSet _) => "set"
  | some (.sortedSet _) => "zset"
  | some (.array _) => "array"
  | some (.stream _) => "stream"

private def rename (store : Store) (source destination : Key) (nx : Bool) : Response × Store :=
  match store source with
  | none => (.error .noSuchKey, store)
  | some value =>
    if source = destination then (.ok (if nx then .integer 0 else .ok), store)
    else if nx && (store destination).isSome then (.ok (.integer 0), store)
    else
      let next := (store.write source none).write destination (some value)
      (.ok (if nx then .integer 1 else .ok), next)

private def copy (store : Store) (source destination : Key) (replace : Bool) : Response × Store :=
  if source = destination then (.error .sameObject, store)
  else match store source with
    | none => (.ok (.integer 0), store)
    | some value =>
      if !replace && (store destination).isSome then (.ok (.integer 0), store)
      else (.ok (.integer 1), store.write destination (some value))

/-- One handler step for admitted standalone primary requests in the shared
expiry-free data profile. Only the reply and logical contents are observed.
Counts fit the upstream reply representation. -/
@[no_expose] def step (store : Store) : Command → Response × Store
  | .exists key more | .touch key more =>
    (.ok (.integer ((key :: more).countP fun k => (store k).isSome)), store)
  | .type key => (.ok (.status (typeName (store key))), store)
  | .rename source destination => rename store source destination false
  | .renamenx source destination => rename store source destination true
  | .copy source destination replace => copy store source destination replace
  | .unlink key more =>
    let (count, next) := deleteKeys store (key :: more)
    (.ok (.integer count), next)

def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

end Silmaril.Servers.Redis.Data.Keyspace

end
