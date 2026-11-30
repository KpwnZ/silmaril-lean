module

public import Silmaril.Servers.Redis.Data.Defs

public section

namespace Silmaril.Servers.Redis.Data.Bitmaps

inductive RangeUnit where
  | byte
  | bit
  deriving DecidableEq, Repr

/-- Inclusive endpoints, with negative indices relative to the end in the given unit. -/
structure Range where
  start : Int
  stop : Int
  unit : RangeUnit := .byte
  deriving DecidableEq, Repr

/-- A unit can be supplied only when an explicit end is present. -/
inductive PosRange where
  | whole
  | from (start : Int)
  | bounded (range : Range)
  deriving DecidableEq, Repr

inductive Operation where
  | and | or | xor | not | diff | diff1 | andor | one
  deriving DecidableEq, Repr

/-- Decoded dense forms. Numeric arguments denote canonical mathematical integers
before the handler's signed 64-bit checks. -/
inductive Command where
  | getbit (key : Key) (offset : Int)
  | setbit (key : Key) (offset value : Int)
  | bitcount (key : Key) (range : Option Range)
  | bitpos (key : Key) (value : Int) (range : PosRange)
  | bitop (op : Operation) (dest first : Key) (more : List Key)
  deriving DecidableEq, Repr

/-- Both GETBIT and SETBIT cap the addressed byte, including on existing strings. -/
private def checkOffset (limits : Limits) (offset : Int) : Except Error Nat :=
  if offset < 0 || 2 ^ 63 ≤ offset || limits.maxBulkLen ≤ offset.toNat / 8 then
    .error .offsetOutOfRange
  else .ok offset.toNat

private def bitMask (offset : Nat) : UInt8 := 128 >>> UInt8.ofNat (offset % 8)

private def testBit (byte : UInt8) (offset : Nat) : Bool := byte &&& bitMask offset != 0

private def integerBit (bit : Bool) : Int := if bit then 1 else 0

private def checkRange (range : Range) : Except Error Unit := do
  checkInteger range.start
  checkInteger range.stop

private def PosRange.check : PosRange → Except Error Unit
  | .whole => .ok ()
  | .from start => checkInteger start
  | .bounded range => checkRange range

private def PosRange.resolve : PosRange → Range
  | .whole => ⟨0, -1, .byte⟩
  | .from start => ⟨start, -1, .byte⟩
  | .bounded range => range

/-- The normalized half-open interval in absolute bit coordinates. -/
private def bitInterval (length : Nat) (range : Range) : Option (Nat × Nat) :=
  let width := match range.unit with
    | .byte => 8
    | .bit => 1
  let size : Int := Int.ofNat (length * 8 / width)
  let clip (i : Int) := max 0 (if i < 0 then size + i else i)
  let first := clip range.start
  let last := min (clip range.stop) (size - 1)
  if first > last then none else some (first.toNat * width, (last + 1).toNat * width)

private def selectBits (bytes : Bytes) (first pastLast : Nat) : List Bool :=
  let startByte := first / 8
  let stopByte := (pastLast + 7) / 8
  let chunk := (bytes.drop startByte).take (stopByte - startByte)
  let bits := chunk.flatMap fun byte => (List.range 8).map (testBit byte)
  (bits.drop (first % 8)).take (pastLast - first)

private def countBits (bytes : Bytes) (range : Range) : Nat :=
  -- BITCOUNT detects reversed negative endpoints before normalization.
  if range.start < 0 && range.stop < 0 && range.stop < range.start then 0
  else
    match bitInterval bytes.length range with
    | none => 0
    | some (first, pastLast) => (selectBits bytes first pastLast).countP id

private def findBit (value : Bool) (range : PosRange) (bytes : Option Bytes) : Int :=
  match bytes with
  | none => if value then -1 else 0
  | some bytes =>
    match bitInterval bytes.length range.resolve with
    | none => -1
    | some (first, pastLast) =>
      match (selectBits bytes first pastLast).findIdx? (· == value) with
      | some index => Int.ofNat (first + index)
      | none =>
        match range with
        | .bounded _ => -1
        | _ => if value then -1 else Int.ofNat pastLast

private def zipBytes (f : UInt8 → UInt8 → UInt8) (left right : Bytes) : Bytes :=
  left.zipWithAll (fun x y => f (x.getD 0) (y.getD 0)) right

private def andBytes := zipBytes (· &&& ·)
private def orBytes := zipBytes (· ||| ·)
private def xorBytes := zipBytes (· ^^^ ·)

private def Operation.check (op : Operation) (more : List Key) : Except Error Unit :=
  let valid := match op with
    | .not => more.isEmpty
    | .diff | .diff1 | .andor => !more.isEmpty
    | _ => true
  if valid then .ok () else .error .invalidBitOpSourceCount

/-- Zip operations preserve the maximum source length and fill absent bytes with zeros. -/
private def Operation.apply (op : Operation) (first : Bytes) (more : List Bytes) : Bytes :=
  match op with
  | .and => more.foldl andBytes first
  | .or => more.foldl orBytes first
  | .xor => more.foldl xorBytes first
  | .not => first.map (fun byte => ~~~byte)
  | .diff => zipBytes (fun a b => a &&& ~~~b) first (more.foldl orBytes [])
  | .diff1 => zipBytes (fun a b => ~~~a &&& b) first (more.foldl orBytes [])
  | .andor => andBytes first (more.foldl orBytes [])
  | .one =>
    let (seen, repeated) := more.foldl (fun (seen, repeated) bytes =>
      (orBytes seen bytes, orBytes repeated (andBytes seen bytes))) (first, [])
    zipBytes (fun a b => a &&& ~~~b) seen repeated

/-- Redis OSS 8.12.0 standalone, dense strings, with bitmap-default-roaring off.
Use valid limits and admitted commands. Initial strings may exceed the current bulk
limit, but their byte lengths fit LONG_MAX / 8. Observe logical replies and stores,
assuming enough memory for allocations. -/
def execute (limits : Limits) (store : Store) : Command → Except Error (Reply × Store)
  | .getbit key offset => do
    let bit ← checkOffset limits offset
    let bytes := (← store.getString key).getD []
    return (.integer (integerBit (testBit (bytes[bit / 8]?.getD 0) bit)), store)
  | .setbit key offset value => do
    let bit ← checkOffset limits offset
    if value != 0 && value != 1 then throw .invalidBitValue
    let bytes := (← store.getString key).getD []
    let index := bit / 8
    let old := bytes[index]?.getD 0
    let new := if value == 1 then old ||| bitMask bit else old &&& ~~~(bitMask bit)
    return (.integer (integerBit (testBit old bit)), store.setString key (setRange bytes index [new]))
  | .bitcount key range => do
    if let some bounds := range then checkRange bounds
    let bytes := (← store.getString key).getD []
    let count := countBits bytes (range.getD ⟨0, -1, .byte⟩)
    return (.integer count, store)
  | .bitpos key value range => do
    checkInteger value
    if value != 0 && value != 1 then throw .invalidBitValue
    range.check
    let bytes ← store.getString key
    return (.integer (findBit (value == 1) range bytes), store)
  | .bitop op dest first more => do
    op.check more
    let a := (← store.getString first).getD []
    let rest ← more.mapM fun key => do return (← store.getString key).getD []
    let result := op.apply a rest
    -- Dense BITOP uses existing source lengths, even above maxBulkLen.
    let next := if result.isEmpty then store.write dest none else store.setString dest result
    return (.integer result.length, next)

@[expose] def step (limits : Limits) (store : Store) (command : Command) : Response × Store :=
  match execute limits store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

@[expose] def atomic (limits : Limits) : State.Atomic Store Command Response :=
  State.Atomic.ofFun (step limits)

end Silmaril.Servers.Redis.Data.Bitmaps

end
