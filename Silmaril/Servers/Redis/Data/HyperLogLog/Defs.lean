module

public import Silmaril.Servers.Redis.Data.Defs

/-!
# Redis OSS 8.12.0 HyperLogLog strings

This shard models the logical reply and stored bytes of admitted PFADD requests
in the standalone LP64 profile of `Data`. The reference is Redis commit
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, `src/hyperloglog.c`.
The separate `HyperLogLog.CountMerge` shard handles bounded PFCOUNT and PFMERGE.
PFDEBUG and PFSELFTEST are deferred. Allocation and resource limits are outside
the model, except for the encoding transition controlled by `hll-sparse-max-bytes`.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.HyperLogLog

inductive Command where
  | pfadd (key : Key) (elements : List Bytes)
  deriving DecidableEq, Repr

abbrev Request := Sum Data.Command Command

private def registerCount : Nat := 16384
private def denseBytes : Nat := registerCount * 6 / 8
private def headerBytes : Nat := 16
private def magic : Bytes := [72, 89, 76, 76] -- HYLL

private def littleEndian (bytes : Array UInt8) (start : Nat) : Nat → UInt64
  | 0 => 0
  | i + 1 => littleEndian bytes start i ||| (bytes[start + i]!.toUInt64 <<< UInt64.ofNat (8 * i))

private def multiplier : UInt64 := 0xc6a4a7935bd1e995
private def mix (v : UInt64) : UInt64 := v ^^^ (v >>> 47)

private def hashBlocks (bytes : Array UInt8) : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | blocks + 1, offset, h =>
    let word := littleEndian bytes offset 8
    let next := (h ^^^ (mix (word * multiplier) * multiplier)) * multiplier
    hashBlocks bytes blocks (offset + 8) next

/-- Redis's endian-neutral MurmurHash64A with the HLL seed. UInt64 arithmetic wraps. -/
@[no_expose]
def hash (input : Bytes) : UInt64 :=
  let bytes := input.toArray
  let blocks := bytes.size / 8
  let h := hashBlocks bytes blocks 0 (0xadc83b19 ^^^ (UInt64.ofNat bytes.size * multiplier))
  let tail := bytes.size % 8
  let h := if tail == 0 then h else (h ^^^ littleEndian bytes (8 * blocks) tail) * multiplier
  mix (mix h * multiplier)

private def rankOf : Nat → UInt64 → Nat
  | 0, _ => 1
  | fuel + 1, bits => if bits &&& 1 != 0 then 1 else 1 + rankOf fuel (bits >>> 1)

/-- The low 14 hash bits select a register. The next 50 bits give the rank,
counting from the least significant bit. A zero suffix yields the sentinel rank 51. -/
@[no_expose]
def registerUpdate (element : Bytes) : Nat × Nat :=
  let h := hash element
  ((h &&& 0x3fff).toNat, rankOf 50 (h >>> 14))

private inductive Run where
  | zero (length : Nat)
  | extendedZero (length : Nat)
  | value (rank length : Nat)

private def Run.length : Run → Nat
  | .zero n | .extendedZero n | .value _ n => n

private def Run.rank : Run → Nat
  | .value rank _ => rank
  | _ => 0

private def Run.width : Run → Nat
  | .extendedZero _ => 2
  | _ => 1

private def Run.encode : Run → Bytes
  | .zero n => [UInt8.ofNat (n - 1)]
  | .extendedZero n => [UInt8.ofNat (0x40 + (n - 1) / 256), UInt8.ofNat (n - 1)]
  | .value rank n => [UInt8.ofNat (0x80 + 4 * (rank - 1) + (n - 1))]

private def Run.fragment (old : Run) (length : Nat) : List Run :=
  if length == 0 then []
  else if old.rank != 0 then [.value old.rank length]
  else if length ≤ 64 then [.zero length]
  else [.extendedZero length]

private def scanSparse (allowTerminator : Bool) (remaining : Nat) (decoded : List Run) :
    Bytes → Option (List Run)
  | [] => if remaining == 0 then some decoded.reverse else none
  | first :: rest =>
    let byte := first.toNat
    if byte < 64 then
      let n := byte + 1
      if n ≤ remaining then scanSparse allowTerminator (remaining - n) (.zero n :: decoded) rest
      else none
    else if byte < 128 then
      match rest with
      | second :: tail =>
        let n := 256 * (byte - 64) + second.toNat + 1
        if n ≤ remaining then
          scanSparse allowTerminator (remaining - n) (.extendedZero n :: decoded) tail
        else none
      | [] =>
        let n := 256 * (byte - 64) + 1
        if allowTerminator && n == remaining then some ((.extendedZero n :: decoded).reverse)
        else none
    else
      let n := byte % 4 + 1
      let rank := (byte - 128) / 4 + 1
      if n ≤ remaining then
        scanSparse allowTerminator (remaining - n) (.value rank n :: decoded) rest
      else none

private def decodeSparse := scanSparse false

/-- Redis scans five opcodes starting at the opcode before the split, or the
start of the payload. A merge spends one iteration and retries at that opcode. -/
private def compact : Nat → List Run → List Run
  | 0, runs => runs
  | fuel + 1, .value a n :: .value b m :: rest =>
    if a == b && n + m ≤ 4 then compact fuel (.value a (n + m) :: rest)
    else .value a n :: compact fuel (.value b m :: rest)
  | fuel + 1, run :: rest => run :: compact fuel rest
  | _, [] => []

private def locate (index : Nat) (before : List Run) : List Run →
    Option (List Run × Nat × Run × List Run)
  | [] => none
  | run :: rest =>
    if index < run.length then some (before, index, run, rest)
    else locate (index - run.length) (run :: before) rest

/-- The last register's window uses the implicit zero terminator in Redis.
Only bytes inside the payload are written. -/
private def denseRaise (bytes : Array UInt8) (index rank : Nat) : Option (Array UInt8) :=
  let offset := index * 6 / 8
  let shift := index * 6 % 8
  let window := bytes[offset]!.toNat + 256 * (bytes[offset + 1]?.getD 0).toNat
  if rank ≤ (window >>> shift) &&& 63 then none
  else
    let mask := 63 <<< shift
    let updated := (window ^^^ (window &&& mask)) ||| (rank <<< shift)
    some ((bytes.setIfInBounds offset (UInt8.ofNat updated)).setIfInBounds
      (offset + 1) (UInt8.ofNat (updated >>> 8)))

private def toDense (runs : List Run) : Array UInt8 := Id.run do
  let mut bytes := Array.replicate denseBytes 0
  let mut index := 0
  for run in runs do
    if run.rank != 0 then
      for i in List.range run.length do
        if let some next := denseRaise bytes (index + i) run.rank then bytes := next
    index := index + run.length
  return bytes

private inductive Registers where
  | sparse (runs : List Run)
  | dense (bytes : Array UInt8)

private def raiseRegister (sparseMaxBytes : Nat) (registers : Registers) (index rank : Nat) :
    Option (Bool × Registers) := do
  match registers with
  | .dense bytes =>
    return match denseRaise bytes index rank with
      | some next => (true, .dense next)
      | none => (false, registers)
  | .sparse runs =>
    let (before, offset, old, rest) ← locate index [] runs
    if rank ≤ old.rank then return (false, registers)
    let replacement := old.fragment offset ++ [.value rank 1] ++
      old.fragment (old.length - offset - 1)
    let width := replacement.foldl (fun n run => n + run.width) 0
    -- Redis checks the growth limit before merging neighboring opcodes.
    let promote := rank > 32 || (old.width < width &&
      sparseMaxBytes < runs.foldl (fun n run => n + run.width) headerBytes + width - old.width)
    if promote then
      let bytes := toDense runs
      let next ← denseRaise bytes index rank
      return (true, .dense next)
    let suffix := replacement ++ rest
    return (true, .sparse (match before with
      | [] => compact 5 suffix
      | prev :: earlier => earlier.reverse ++ compact 5 (prev :: suffix)))

private def raise (sparseMaxBytes : Nat) (registers : Registers) (element : Bytes) :
    Option (Bool × Registers) :=
  let (index, rank) := registerUpdate element
  raiseRegister sparseMaxBytes registers index rank

private def addAll (sparseMaxBytes : Nat) (registers : Registers) (elements : List Bytes) :
    Option (Bool × Registers) :=
  elements.foldlM (fun (changed, current) element => do
    let (raised, next) ← raise sparseMaxBytes current element
    return (changed || raised, next)) (false, registers)

private def emptyString : Bytes := magic ++ [1] ++ List.replicate 11 0 ++ [127, 255]

/-- The HLL string header check, including the exact length for dense encoding. -/
@[no_expose]
def validHeader (bytes : Bytes) : Bool :=
  headerBytes ≤ bytes.length && bytes.take 4 == magic &&
    (bytes[4]? == some 1 || (bytes[4]? == some 0 && bytes.length == headerBytes + denseBytes))

/-- Sparse opcodes must consume the payload and span exactly 16384 registers. -/
@[no_expose]
def validSparsePayload (payload : Bytes) : Bool :=
  (decodeSparse registerCount [] payload).isSome

private def pfadd (sparseMaxBytes : Nat) (store : Store) (key : Key) (elements : List Bytes) :
    Option (Response × Store) :=
  match store.getString key with
  | .error reason => some (.error reason, store)
  | .ok value => do
    let bytes := value.getD emptyString
    if !validHeader bytes then return (.error .invalidHyperLogLogString, store)
    if elements.isEmpty && value.isSome then return (.ok (.integer 0), store)
    let payload := bytes.drop headerBytes
    let registers ← if bytes[4]? == some 0 then pure (.dense payload.toArray)
      else .sparse <$> decodeSparse registerCount [] payload
    let (changed, next) ← addAll sparseMaxBytes registers elements
    if !changed && value.isSome then return (.ok (.integer 0), store)
    let (encoding, encoded) : UInt8 × Bytes := match next with
      | .dense data => (0, data.toList)
      | .sparse runs => (1, runs.flatMap Run.encode)
    let header := (bytes.take headerBytes).set 4 encoding
    let header := header.set 15 (bytes[15]! ||| 0x80)
    return (.ok (.integer 1), store.setString key (header ++ encoded))

/-- `sparseMaxBytes` is Redis's fixed per-run configuration in `[0, 2^63 - 1]`
(default 3000).
PFADD with elements requires a sparse payload of complete opcodes spanning
exactly 16384 registers. For a header-valid string that fails this guard, `none`
means no model transition. Redis scans the touched prefix and can succeed or
report corruption, possibly after earlier elements have modified the string.
Key-only PFADD checks just the header, as Redis does. Dense strings have exactly
12288 payload bytes. Reserved header bytes and low cached-count bits are preserved. -/
@[no_expose]
def step (limits : Limits) (sparseMaxBytes : Nat) (store : Store) :
    Request → Option (Response × Store)
  | .inl command => some (Data.step limits store command)
  | .inr (.pfadd key elements) => pfadd sparseMaxBytes store key elements

def atomic (limits : Limits) (sparseMaxBytes : Nat) : State.Atomic Store Request Response :=
  fun store request reply next => step limits sparseMaxBytes store request = some (reply, next)

end Silmaril.Servers.Redis.Data.HyperLogLog

end
