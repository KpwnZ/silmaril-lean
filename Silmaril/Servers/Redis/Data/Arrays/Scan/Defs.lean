module

public import Silmaril.Servers.Redis.Data.Arrays.Defs

/-!
# ARSCAN over the Redis OSS 8.12.0 sparse-array model

This module adds `ARSCAN key start end [LIMIT count]` to the sparse-array model
`Data.Arrays`. It reuses that model's values, index conversion `parseIndex` and key lookup,
and the shared `Data.Store`. It adds no array representation and no parser or routing. Every
`Arrays.Command` runs through `Arrays.step` unchanged, with its error wrapped in `Error.base`.

Source (`src/t_array.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `arscanCommand` (lines 829-880) converts `start`, then `end`, with
  `arrayParseIndexOrReply` (lines 81-102, the conversion `parseIndex` models). It then reads
  LIMIT with `getLongLongFromObjectOrReply` and rejects a count at or below zero. Only after
  that does it look up the key: WRONGTYPE for a non-array value, an empty array for a missing
  key. The handler never writes (`READONLY` in `src/commands/arscan.json`).
* `arScanIterInit` and `arScanIterNext` (lines 534-815) walk the occupied slots with indices
  in `[min start end, max start end]`, from high to low when `start > end`, else from low to
  high. They skip holes. An occupied slot is never empty (`arIsEmpty` is a null check,
  `src/sparsearray.h` line 192), so empty bytes are a value. Each slot gives the nested pair
  `[index, value]`, and LIMIT stops after `count` pairs.

The model observes the logical reply, the error and the store. The slice layout (flat
directory or superdir, dense or sparse slices) is outside the observation: the claim that the
iterator yields exactly `window` on every layout is a reading of the cited lines, sampled by
the probe, not a proof about the C code. Byte decoding of the arguments, the LIMIT keyword
spelling, arity, and the RESP serialization of indices at or above `2^63` are upstream facts
recorded with the probe, not modeled.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Arrays

namespace Scan

/-- The landed array errors, and the two LIMIT errors of ARSCAN. -/
inductive Error where
  | base (reason : Arrays.Error)
  /-- The LIMIT count lies outside `long long`. -/
  | invalidInteger
  /-- The LIMIT count is zero or negative. -/
  | limitNotPositive
  deriving DecidableEq, Repr

abbrev Response := Except Error Reply

/-- ARSCAN, plus every landed array form. Integers stand for canonical decimal arguments. -/
inductive Command where
  | base (command : Arrays.Command)
  /-- `ARSCAN key start end [LIMIT count]`. -/
  | arscan (key : Key) (start stop : Int) (limit : Option Int)
  deriving DecidableEq, Repr

/-- `getLongLongFromObjectOrReply`, then the positivity check. `none` means no LIMIT, which
Redis runs with `UINT64_MAX` remaining, more than any array holds. -/
def checkLimit : Option Int → Except Error (Option Nat)
  | none => .ok none
  | some count =>
    if count < -(2 ^ 63) ∨ 2 ^ 63 ≤ count then .error .invalidInteger
    else if count ≤ 0 then .error .limitNotPositive
    else .ok (some count.toNat)

/-- The occupied slots with indices between `start` and `stop`, both included: ascending
when `start ≤ stop`, else descending. -/
def window (array : SparseArray) (start stop : Nat) : List (Nat × Bytes) :=
  let inRange := array.entries.filter fun entry =>
    min start stop ≤ entry.1 && entry.1 ≤ max start stop
  if start ≤ stop then inRange else inRange.reverse

/-- The first `count` pairs when LIMIT is given. -/
def truncate (limit : Option Nat) (pairs : List (Nat × Bytes)) : List (Nat × Bytes) :=
  limit.elim pairs pairs.take

/-- One nested `[index, value]` reply. -/
def pairReply (entry : Nat × Bytes) : Reply :=
  .array [.integer entry.1, .bulk entry.2]

/-- The ARSCAN reply: `start`, `end` and LIMIT are checked before the key lookup. -/
def scan (store : Store) (key : Key) (start stop : Int) (limit : Option Int) :
    Except Error Reply := do
  let start ← (parseIndex start).mapError .base
  let stop ← (parseIndex stop).mapError .base
  let limit ← checkLimit limit
  let array ← (execute.lookup store key).mapError .base
  return .array ((truncate limit (window array start stop)).map pairReply)

def step (store : Store) : Command → Response × Store
  | .base command =>
    let (response, next) := Arrays.step store command
    (response.mapError .base, next)
  | .arscan key start stop limit => (scan store key start stop limit, store)

def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

end Scan

end Silmaril.Servers.Redis.Data.Arrays

end
