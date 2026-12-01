module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs

/-!
# Bounded Redis OSS 8.12.0 PFCOUNT and PFMERGE

Typed commands over the standalone LP64 store, observing logical replies and
the full string bytes. Single-key PFCOUNT admits cache hits and all-zero
registers. Multi-key PFCOUNT admits a zero register union. Redis's estimator
returns zero in this case: the all-zero histogram gives sigma(1) = infinity.
No other computed estimate is modeled. PFMERGE uses the original destination
and source registers, in argument order for validation, with index-ordered
writeback in the all-sparse case.

The observation omits allocation, object identity, expiry, dirty counters,
notifications and propagation. Redis dirties successful single-key cache
fills and all successful merges, even if the resulting bytes compare equal.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge

inductive Command where
  | pfcount (key : Key) (more : List Key)
  | pfmerge (destination : Key) (sources : List Key)
  deriving DecidableEq, Repr

inductive Error where
  | inherited (reason : Data.Error)
  | corruptSparse
  deriving DecidableEq, Repr

abbrev Response := Except Error Data.Reply

/-- Read the little-endian count when the invalidation bit is clear.
The caller checks the HLL header first. The payload may be malformed. -/
@[no_expose]
def cachedCardinality (bytes : Bytes) : Option UInt64 := do
  let last ← bytes[15]?
  if last &&& 0x80 == 0 then some (littleEndian bytes.toArray 8 8) else none

/-- Replace all eight count bytes, preserving the preceding header and payload. -/
def writeZeroCache (bytes : Bytes) : Bytes :=
  bytes.take 8 ++ List.replicate 8 0 ++ bytes.drop 16

/-- Set only the invalidation bit of a validated header. -/
def invalidateCache (bytes : Bytes) : Bytes :=
  bytes.set 15 (bytes[15]! ||| 0x80)

private abbrev Checked := ExceptT Error Option

private def readHeader (store : Store) (key : Key) : Checked (Option Bytes) :=
  ExceptT.mk <| some <| match store.getString key with
  | .error reason => .error (.inherited reason)
  | .ok none => .ok none
  | .ok (some bytes) =>
    if validHeader bytes then .ok (some bytes) else .error (.inherited .invalidHyperLogLogString)

private def readRegisters (bytes : Bytes) : Checked Registers :=
  let payload := bytes.drop headerBytes
  if bytes[4]? == some 0 then pure (.dense payload.toArray)
  else match decodeSparse registerCount [] payload with
    | some runs => pure (.sparse runs)
    | none =>
      -- The C scans can use the SDS zero terminator for a final XZERO.
      -- Exclude strings accepted only by reading that terminator.
      if (scanSparse true registerCount [] payload).isSome then ExceptT.mk none
      else throw .corruptSparse

private def readKey (store : Store) (key : Key) : Checked (Option (Bytes × Registers)) := do
  match ← readHeader store key with
  | none => return none
  | some bytes => return some (bytes, ← readRegisters bytes)

private abbrev Ranks := Vector Nat registerCount

private def ranksOf : Registers → Ranks
  | .sparse runs =>
    let expanded := (runs.flatMap fun run => List.replicate run.length run.rank).toArray
    Vector.ofFn fun i => expanded[i.val]!
  | .dense bytes => Vector.ofFn fun i =>
    let offset := i.val * 6 / 8
    let shift := i.val * 6 % 8
    let window := bytes[offset]!.toNat + 256 * (bytes[offset + 1]?.getD 0).toNat
    (window >>> shift) &&& 63

private structure Sketch where
  dense : Bool
  ranks : Ranks

private def Sketch.empty : Sketch := ⟨false, Vector.replicate registerCount 0⟩

private def sketch : Option (Bytes × Registers) → Sketch
  | none => .empty
  | some (_, registers) =>
    ⟨(match registers with | .dense _ => true | .sparse _ => false), ranksOf registers⟩

private def Sketch.join (a b : Sketch) : Sketch :=
  ⟨a.dense || b.dense, a.ranks.zipWith max b.ranks⟩

private def zeroRanks (ranks : Ranks) : Bool :=
  ranks.all (· == 0)

private def collect (store : Store) (acc : Sketch) : List Key → Checked Sketch
  | [] => pure acc
  | key :: rest => do
    let input ← readKey store key
    collect store (acc.join (sketch input)) rest

private def countRegisters (bytes : Bytes) : Checked Registers :=
  -- hllSparseRegHisto takes an int payload length.
  if bytes[4]? == some 1 && 2147483647 < (bytes.drop headerBytes).length then ExceptT.mk none
  else readRegisters bytes

/-- Check that the header and register payload admit the all-zero estimator case. -/
@[no_expose]
def validatedZero (bytes : Bytes) : Bool :=
  validHeader bytes &&
    match (countRegisters bytes).run with
    | some (.ok registers) => zeroRanks (ranksOf registers)
    | _ => false

private def countOne (store : Store) (key : Key) : Checked (Data.Reply × Option Bytes) := do
  let some bytes ← readHeader store key | return (.integer 0, none)
  if let some card := cachedCardinality bytes then
    return (.integer (Int.ofNat card.toNat), none)
  let registers ← countRegisters bytes
  if zeroRanks (ranksOf registers) then return (.integer 0, some (writeZeroCache bytes))
  else ExceptT.mk none

private def countMany (store : Store) (keys : List Key) : Checked (Data.Reply × Option Bytes) := do
  let union ← collect store .empty keys
  if zeroRanks union.ranks then return (.integer 0, none)
  else ExceptT.mk none

private def writeSparseRegisters (sparseMaxBytes : Nat) (ranks : Ranks) (initial : Registers)
    (indices : List (Fin registerCount)) : Option Registers :=
  indices.foldlM (fun registers i => do
    let rank := ranks[i]
    if rank == 0 then return registers
    Prod.snd <$> raiseRegister sparseMaxBytes registers i.val rank) initial

private def writeMerge (sparseMaxBytes : Nat) (input : Option (Bytes × Registers))
    (union : Sketch) : Option Bytes := do
  let (base, initial) := input.getD (emptyString, .sparse [.extendedZero registerCount])
  let indices := List.finRange registerCount
  let final ← if union.dense then
    pure (.dense (indices.foldl (fun bytes i =>
      (denseRaise bytes i.val union.ranks[i]).getD bytes) (Array.replicate denseBytes 0)))
  else if zeroRanks union.ranks then pure initial
  else writeSparseRegisters sparseMaxBytes union.ranks initial indices
  let (encoding, payload) : UInt8 × Bytes := match final with
    | .dense bytes => (0, bytes.toList)
    | .sparse runs => (1, runs.flatMap Run.encode)
  return invalidateCache ((base.take headerBytes).set 4 encoding ++ payload)

private def merge (sparseMaxBytes : Nat) (store : Store) (destination : Key)
    (sources : List Key) : Checked (Data.Reply × Option Bytes) := do
  let input ← readKey store destination
  let union ← collect store (sketch input) sources
  let bytes ← ExceptT.lift (writeMerge sparseMaxBytes input union)
  return (.ok, some bytes)

private def finish (store : Store) (key : Key) (result : Checked (Data.Reply × Option Bytes)) :
    Option (Response × Store) :=
  match result.run with
  | none => none
  | some (.error reason) => some (.error reason, store)
  | some (.ok (reply, none)) => some (.ok reply, store)
  | some (.ok (reply, some bytes)) => some (.ok reply, store.setString key bytes)

/-- `sparseMaxBytes` is the fixed per-run setting, from 0 to 2^63 - 1.
Strict sparse input validation requires complete opcodes spanning 16384
registers. A payload accepted by Redis only through a terminal XZERO's SDS
terminator, or a single-key sparse cache miss beyond C's signed int payload
length, is outside this step. `none` denotes an unsupported transition. -/
@[no_expose]
def step (sparseMaxBytes : Nat) (store : Store) : Command → Option (Response × Store)
  | .pfcount key [] => finish store key (countOne store key)
  | .pfcount key (next :: more) => finish store key (countMany store (key :: next :: more))
  | .pfmerge destination sources =>
    finish store destination (merge sparseMaxBytes store destination sources)

def atomic (sparseMaxBytes : Nat) : State.Atomic Store Command Response :=
  fun store command reply next => step sparseMaxBytes store command = some (reply, next)

end Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge
