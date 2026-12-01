module

import Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Thms
import all Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs
meta import Silmaril.Servers.Redis.Data.Defs
meta import Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs

namespace Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge

private def dest : Key := [0, 255]
private def source : Key := [13, 10]
private def missing : Key := []
private def bad : Key := [1]
private def malformed : Key := [2]
private def list : Key := [3]

private def sparse (cache payload : Bytes) (reserved : Bytes := [0, 0, 0]) : Bytes :=
  [72, 89, 76, 76, 1] ++ reserved ++ cache ++ payload

private def dense (cache payload : Bytes) (reserved : Bytes := [0, 0, 0]) : Bytes :=
  [72, 89, 76, 76, 0] ++ reserved ++ cache ++ payload

private def zeroCache : Bytes := List.replicate 8 0
private def stale : Bytes := [3, 2, 1, 0, 0, 0, 0, 128]
private def emptyPayload : Bytes := [127, 255]

private def count (store : Store) (key : Key) (more : List Key := []) :=
  step 3000 store (.pfcount key more)

private def changedString (result : Option (Response × Store)) (key : Key) : Option Bytes := do
  let (response, store) ← result
  match response with
  | .ok _ => (store.getString key).toOption.join
  | .error _ => none

private def cachedBytes : Bytes := sparse [1, 2, 3, 4, 5, 6, 7, 127] [127] [97, 98, 99]
private def cached : Store := Store.empty.setString dest cachedBytes

-- Cache hits read the integer even when the sparse payload would give INVALIDOBJ.
example : count cached dest = some (.ok (.integer 0x7f07060504030201), cached) := rfl
example : count cached dest [dest] = some (.error .corruptSparse, cached) := rfl
example : count Store.empty dest = some (.ok (.integer 0), Store.empty) := rfl

private def zeroSparse : Bytes := sparse stale [0, 127, 254] [97, 98, 99]
private def zeroDense : Bytes := dense stale (List.replicate 12288 0)
private def zeroStore : Store := (Store.empty.setString dest zeroSparse).setString source zeroDense

-- Exhaust the real register width and check complete post-command strings.
#guard validatedZero zeroSparse && validatedZero zeroDense
#guard changedString (count zeroStore dest) dest == some (sparse zeroCache [0, 127, 254] [97, 98, 99])
#guard changedString (count zeroStore source) source == some (dense zeroCache (List.replicate 12288 0))
#guard (match count zeroStore dest [source, missing, dest] with
  | some (.ok (.integer 0), next) => (next.getString dest).toOption.join == some zeroSparse &&
      (next.getString source).toOption.join == some zeroDense
  | _ => false)

private def errors : Store := ((Store.empty.setString bad (dense zeroCache emptyPayload)).setString
  malformed (sparse stale (emptyPayload ++ [0]))).write list (some (.list [0] []))

example : validatedZero (dense zeroCache emptyPayload) = false := rfl
example : count errors bad = some (.error (.inherited .invalidHyperLogLogString), errors) := rfl
example : count errors list [malformed] = some (.error (.inherited .wrongType), errors) := rfl
example : count errors malformed [list] = some (.error .corruptSparse, errors) := rfl
example : step 3000 errors (.pfmerge missing [bad, malformed]) =
    some (.error (.inherited .invalidHyperLogLogString), errors) := rfl
example : step 3000 errors (.pfmerge malformed [list]) = some (.error .corruptSparse, errors) := rfl

-- The complete-opcode guard excludes this XZERO, which Redis reads with an SDS terminator.
private def terminal : Store := Store.empty.setString source (sparse stale [64, 254, 127])
example : count terminal source = none := rfl
example : count terminal source [missing] = none := rfl
example : step 3000 terminal (.pfmerge dest [source]) = none := rfl

example : step 3000 Store.empty (.pfmerge dest [missing, dest, missing]) =
    some (.ok .ok, Store.empty.setString dest (sparse (zeroCache.set 7 128) emptyPayload)) :=
  pfmerge_all_missing 3000 Store.empty dest [missing, dest, missing] (by intros; rfl)

private def destBytes : Bytes := sparse (zeroCache.set 0 123) [132, 127, 254] [97, 98, 99]
private def sourceBytes : Bytes := sparse (zeroCache.set 0 91) [128, 136, 127, 253]
private def inputs : Store := (Store.empty.setString dest destBytes).setString source sourceBytes
private def mergedCache : Bytes := (zeroCache.set 0 123).set 7 128
private def sparseUnion : Bytes := sparse mergedCache [132, 136, 127, 253] [97, 98, 99]

#guard changedString (step 3000 inputs (.pfmerge dest [dest, source, source])) dest == some sparseUnion
#guard changedString (step 3000 inputs (.pfmerge dest [source])) source == some sourceBytes
#guard changedString (step 3000 inputs (.pfmerge dest [])) dest == some (invalidateCache destBytes)
#guard (count inputs dest [source]).isNone
#guard (count (Store.empty.setString dest sparseUnion) dest).isNone

private def densePayload : Bytes := [65, 1, 0] ++ List.replicate 12284 0 ++ [204]
private def mixed : Store := inputs.setString source (dense zeroCache densePayload)
private def denseUnion : Bytes := dense mergedCache (densePayload.set 0 66) [97, 98, 99]

#guard changedString (step 3000 mixed (.pfmerge dest [source])) dest == some denseUnion

private def thresholdPayload : Bytes := [87, 49, 132, 104, 204]
private def threshold : Store := Store.empty.setString source (sparse stale thresholdPayload)
private def promoted : Bytes := List.replicate 4453 0 ++ [32] ++ List.replicate (12288 - 4454) 0

#guard changedString (step 21 threshold (.pfmerge dest [source])) dest ==
  some (sparse (zeroCache.set 7 128) thresholdPayload)
#guard changedString (step 20 threshold (.pfmerge dest [source])) dest ==
  some (dense (zeroCache.set 7 128) promoted)
#guard changedString (step 20 threshold (.pfmerge source [source])) source ==
  some (sparse stale thresholdPayload)

end Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge
