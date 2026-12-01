module

public import Silmaril.Prelude.KLBytes.Defs

/-!
# Bounded incremental CSV/TSV over bytes

A small, explicit family of delimited-text dialects, read one byte at a time. A `Config` picks
the delimiter (comma or tab), the quoting rule (quotes literal, or RFC 4180-style double
quotes), the row width policy, blank-line handling and two buffer bounds. The four presets are
`Config.csv`, `Config.csvLiteral`, `Config.tsv` and `Config.tsvQuoted`. None of them claims full
compliance with RFC 4180, the IANA `text/tab-separated-values` registration, or any other CSV
or TSV implementation: the rules below are the whole specification.

## Reading model

`step cfg s b` consumes one byte and returns the next `State` plus the record it completed, if
any. `feed` runs `step` over a chunk and `finish` handles end of input. `parse` is `feed` from
`State.init` followed by `finish`. Chunk boundaries never matter (`Thms`: `feed_append`), so the
same reader serves whole inputs, arbitrary chunks and the leaves of a `KBytes` tree
(`feedKBytes`, `parseKLBytes`). The reader never splits text into physical lines first: an LF
inside a quoted field is data, not a record boundary.

The state buffers only the current record: at most `maxFields` completed fields and one
partial field of at most `maxFieldBytes` bytes (`Thms`: `step_bounded`). Exceeding either
bound is an error, not a truncation. Completed records are handed to the caller and not kept.

## Bytes

Everything is bytes. The only special bytes are the delimiter (`2C` or `09`), LF (`0A`), CR
(`0D`) and, when quoting is `doubled`, the double quote (`22`). All of them are ASCII, so a
byte at or above `80` is always field data and the reader never splits a UTF-8 sequence. Fields
are returned as raw bytes with no UTF-8 validation, no trimming of spaces, and no escape
processing beyond doubled quotes (a backslash is an ordinary byte). A UTF-8 byte-order mark is
data in the first field.

## Records and separators

* **Separators.** Outside a quoted field a record ends at LF or at CR LF. Both are accepted, and
  may be mixed within one input; each record reports its `Ending`. A CR not immediately followed
  by LF outside quotes is the error `loneCR` at the CR's offset, including a CR at the end of the
  input.
* **Empty input** has zero records.
* **Final separator.** A separator ends the record before it. It does not start a record, so
  `a LF` is one record and `a LF LF` is two (the second is blank). Nothing after the last
  separator means no further record.
* **Missing final separator.** A nonempty last record without a separator is accepted with
  `ending = .eof`. Callers who require a final separator can check the last record's ending.
* **Blank lines.** A record start followed directly by LF or CR LF is a blank line. It is a
  record with one empty field, unless `skipBlankLines` is set, in which case it is dropped and
  does not get a record index. A line with only a delimiter is not blank: it has two empty
  fields. `""` followed by a separator is not blank either: it is one quoted empty field.
* **Fields.** Every record has at least one field. The delimiter always separates fields, so
  `a,,b` has an empty middle field and `a,b,` ends with an empty third field.
* **Row width.** `ragged` accepts records of any width. `uniform` fixes the width of the first
  emitted record and rejects any later record of another width with `widthMismatch` at that
  record's start offset. Skipped blank lines are not checked.

## Quoting

* **`literal`.** The double quote is ordinary data everywhere. A field cannot contain the
  delimiter, LF or CR.
* **`doubled`.** A double quote is special only as the first byte of a field, where it opens a
  quoted field. Elsewhere in an unquoted field it is data, so `a"b` is the three bytes `a"b`.
  Inside a quoted field every byte is data, including the delimiter, LF and CR (a CR LF inside
  quotes is kept as both bytes, not normalized), except the quote: two quotes stand for one
  quote byte, and a single quote closes the field. After the closing quote the next byte must be
  the delimiter, LF, CR (which must then be followed by LF) or the end of input; any other byte
  is the error `afterClosingQuote` at that byte. End of input inside a quoted field is the error
  `unterminatedQuote` at the opening quote.

## Errors

`Error.offset` is a zero-based absolute byte offset into the whole input (the sum of all fed
chunks): the offending byte for `loneCR`, `afterClosingQuote` and `fieldTooLong`, the delimiter
that would open field `maxFields + 1` for `tooManyFields` (with `maxFields = 0`, the separator or
end of input that ends the record), the opening quote for `unterminatedQuote`, and the record's
first byte for `widthMismatch`. `Error.record` is the
index the failing record would have had. Reading stops at the first error.
-/

@[expose] public section

namespace Silmaril.Formats.Delimited

/-- The field delimiter. -/
inductive Delimiter where
  /-- `2C` -/
  | comma
  /-- `09` -/
  | tab
  deriving DecidableEq, Repr

/-- The delimiter byte. -/
def Delimiter.byte : Delimiter → UInt8
  | .comma => 0x2C
  | .tab => 0x09

/-- How the double quote `22` is treated. -/
inductive Quoting where
  /-- Quotes are ordinary data; fields cannot contain the delimiter, CR or LF. -/
  | literal
  /-- A quote at the start of a field opens a quoted field; `""` inside stands for `"`. -/
  | doubled
  deriving DecidableEq, Repr

/-- Whether records must all have the width of the first record. -/
inductive RowWidth where
  | ragged
  | uniform
  deriving DecidableEq, Repr

/-- A dialect together with its buffer bounds. -/
structure Config where
  delimiter : Delimiter
  quoting : Quoting
  rowWidth : RowWidth := .ragged
  /-- Drop blank lines instead of reading each as one empty field. -/
  skipBlankLines : Bool := false
  /-- The most bytes one field may hold (after undoubling quotes). -/
  maxFieldBytes : Nat := 4096
  /-- The most fields one record may hold. -/
  maxFields : Nat := 256
  deriving DecidableEq, Repr

/-- Comma-separated, RFC 4180-style double quotes. -/
def Config.csv : Config := { delimiter := .comma, quoting := .doubled }

/-- Comma-separated, quotes are data. -/
def Config.csvLiteral : Config := { delimiter := .comma, quoting := .literal }

/-- Tab-separated, quotes are data (no escapes: fields cannot contain tab, CR or LF). -/
def Config.tsv : Config := { delimiter := .tab, quoting := .literal }

/-- Tab-separated, with the same double-quote rule as `Config.csv`. -/
def Config.tsvQuoted : Config := { delimiter := .tab, quoting := .doubled }

/-- How a record ended. -/
inductive Ending where
  | lf
  | crlf
  /-- At end of input, with no separator. -/
  | eof
  deriving DecidableEq, Repr

/-- A completed record. -/
structure Record where
  /-- Zero-based record number. Skipped blank lines are not counted. -/
  index : Nat
  /-- The absolute offset of the record's first byte. -/
  start : Nat
  /-- The fields, as raw bytes. There is always at least one. -/
  fields : List (List UInt8)
  ending : Ending
  deriving DecidableEq, Repr

inductive ErrorKind where
  /-- A CR outside quotes not followed by LF. -/
  | loneCR
  /-- A byte other than delimiter, CR, LF or end of input after a closing quote. -/
  | afterClosingQuote
  /-- End of input inside a quoted field. -/
  | unterminatedQuote
  /-- A field longer than `maxFieldBytes`. -/
  | fieldTooLong
  /-- A record with more than `maxFields` fields. -/
  | tooManyFields
  /-- Under `uniform`, a record whose width differs from the first record's. -/
  | widthMismatch (expected actual : Nat)
  deriving DecidableEq, Repr

structure Error where
  kind : ErrorKind
  /-- Absolute byte offset; see the module documentation for each kind. -/
  offset : Nat
  /-- The index the failing record would have had. -/
  record : Nat
  deriving DecidableEq, Repr

/-- Where the reader is within a record. -/
inductive Mode where
  /-- At the start of a field: at a record start, or after a delimiter. -/
  | fieldStart
  /-- Inside an unquoted field. -/
  | unquoted
  /-- Inside a quoted field. -/
  | quoted
  /-- Just after a quote inside a quoted field: a closing quote, or the first of a pair. -/
  | quoteSeen
  /-- Just after a CR outside quotes. `blank` records that the CR began the record. -/
  | cr (blank : Bool)
  deriving DecidableEq, Repr

/-- The reader state. It holds only the current record. -/
structure State where
  mode : Mode
  /-- Bytes consumed so far. -/
  offset : Nat
  /-- Records emitted so far. -/
  index : Nat
  recordStart : Nat
  /-- The offset of the current quoted field's opening quote. -/
  quoteStart : Nat
  /-- The current field's bytes, reversed, and their count. -/
  field : List UInt8
  fieldLen : Nat
  /-- The current record's completed fields, reversed, and their count. -/
  fields : List (List UInt8)
  fieldCount : Nat
  /-- Under `uniform`, the width of the first record once it is known. -/
  width : Option Nat
  deriving DecidableEq, Repr

/-- The buffers of `s` respect the bounds of `cfg`, and the cached counts are their lengths. -/
def State.Bounded (cfg : Config) (s : State) : Prop :=
  s.field.length = s.fieldLen ∧ s.fieldLen ≤ cfg.maxFieldBytes ∧
    s.fields.length = s.fieldCount ∧ s.fieldCount ≤ cfg.maxFields

/-- Before any input. -/
def State.init : State := ⟨.fieldStart, 0, 0, 0, 0, [], 0, [], 0, none⟩

namespace Internal

def lf : UInt8 := 0x0A
def cr : UInt8 := 0x0D
def quote : UInt8 := 0x22

def fail {α : Type} (s : State) (kind : ErrorKind) (offset : Nat) : Except Error α :=
  .error ⟨kind, offset, s.index⟩

/-- Append a byte to the current field, within `maxFieldBytes`. `s.offset` is the byte. -/
def push (cfg : Config) (s : State) (b : UInt8) (mode : Mode) : Except Error State :=
  if s.fieldLen < cfg.maxFieldBytes then
    .ok { s with mode, offset := s.offset + 1, field := b :: s.field, fieldLen := s.fieldLen + 1 }
  else fail s .fieldTooLong s.offset

/-- Complete the current field, within `maxFields`. The byte at `s.offset` completed it. -/
def addField (cfg : Config) (s : State) : Except Error State :=
  if s.fieldCount < cfg.maxFields then
    .ok { s with field := [], fieldLen := 0, fields := s.field.reverse :: s.fields,
                 fieldCount := s.fieldCount + 1 }
  else fail s .tooManyFields s.offset

/-- Start the next record after the separator byte at `s.offset`. -/
def nextRecord (s : State) (index : Nat) (width : Option Nat) : State :=
  ⟨.fieldStart, s.offset + 1, index, s.offset + 1, s.quoteStart, [], 0, [], 0, width⟩

/-- Complete the current record. The byte at `s.offset` (or end of input) completed it. -/
def endRecord (cfg : Config) (s : State) (ending : Ending) : Except Error (State × Record) := do
  let s ← addField cfg s
  let n := s.fieldCount
  let width ← match cfg.rowWidth, s.width with
    | .ragged, w => pure w
    | .uniform, none => pure (some n)
    | .uniform, some w =>
      if w = n then pure (some w) else fail s (.widthMismatch w n) s.recordStart
  pure (nextRecord s (s.index + 1) width, ⟨s.index, s.recordStart, s.fields.reverse, ending⟩)

/-- A record ended at LF or CR LF; `blank` lines may be skipped. -/
def endLine (cfg : Config) (s : State) (blank : Bool) (ending : Ending) :
    Except Error (State × Option Record) :=
  if blank && cfg.skipBlankLines then .ok (nextRecord s s.index s.width, none)
  else do
    let (s, r) ← endRecord cfg s ending
    pure (s, some r)

/-- Complete a field at the delimiter at `s.offset`, which opens one more field. -/
def delimit (cfg : Config) (s : State) : Except Error (State × Option Record) :=
  if s.fieldCount + 1 < cfg.maxFields then do
    let s ← addField cfg s
    pure ({ s with mode := .fieldStart, offset := s.offset + 1 }, none)
  else fail s .tooManyFields s.offset

def toCR (s : State) (blank : Bool) : Except Error (State × Option Record) :=
  .ok ({ s with mode := .cr blank, offset := s.offset + 1 }, none)

def data (cfg : Config) (s : State) (b : UInt8) (mode : Mode) :
    Except Error (State × Option Record) := do
  pure (← push cfg s b mode, none)

end Internal

open Internal

/-- Consume one byte. The result may include the record that this byte completed. -/
def step (cfg : Config) (s : State) (b : UInt8) : Except Error (State × Option Record) :=
  match s.mode with
  | .fieldStart =>
    if b = cfg.delimiter.byte then delimit cfg s
    else if b = lf then endLine cfg s (s.fieldCount == 0) .lf
    else if b = cr then toCR s (s.fieldCount == 0)
    else if cfg.quoting = .doubled ∧ b = quote then
      .ok ({ s with mode := .quoted, offset := s.offset + 1, quoteStart := s.offset }, none)
    else data cfg s b .unquoted
  | .unquoted =>
    if b = cfg.delimiter.byte then delimit cfg s
    else if b = lf then endLine cfg s false .lf
    else if b = cr then toCR s false
    else data cfg s b .unquoted
  | .quoted =>
    if b = quote then .ok ({ s with mode := .quoteSeen, offset := s.offset + 1 }, none)
    else data cfg s b .quoted
  | .quoteSeen =>
    if b = quote then data cfg s b .quoted
    else if b = cfg.delimiter.byte then delimit cfg s
    else if b = lf then endLine cfg s false .lf
    else if b = cr then toCR s false
    else fail s .afterClosingQuote s.offset
  | .cr blank =>
    if b = lf then endLine cfg s blank .crlf
    else fail s .loneCR (s.offset - 1)

/-- Consume a chunk, returning the records it completed, in order. -/
def feed (cfg : Config) : State → List UInt8 → Except Error (State × List Record)
  | s, [] => .ok (s, [])
  | s, b :: bs => do
    let (s, r) ← step cfg s b
    let (s, rs) ← feed cfg s bs
    pure (s, r.toList ++ rs)

/-- End of input: complete the last record, if there is one. -/
def finish (cfg : Config) (s : State) : Except Error (Option Record) :=
  match s.mode with
  | .fieldStart =>
    if s.fieldCount = 0 then .ok none
    else (fun p => some p.2) <$> endRecord cfg s .eof
  | .unquoted | .quoteSeen => (fun p => some p.2) <$> endRecord cfg s .eof
  | .quoted => fail s .unterminatedQuote s.quoteStart
  | .cr _ => fail s .loneCR (s.offset - 1)

/-- Read a whole input. -/
def parse (cfg : Config) (bytes : List UInt8) : Except Error (List Record) := do
  let (s, rs) ← feed cfg .init bytes
  let last ← finish cfg s
  pure (rs ++ last.toList)

/-- The fields of each record of a whole input. -/
def parseRows (cfg : Config) (bytes : List UInt8) : Except Error (List (List (List UInt8))) :=
  (·.map Record.fields) <$> parse cfg bytes

/-- Feed the leaves of a byte tree left to right, each leaf as one chunk. -/
def feedKBytes (cfg : Config) : State → KBytes → Except Error (State × List Record)
  | s, .leaf n v => feed cfg s (KBytes.unpack n v)
  | s, .node _ l r => do
    let (s, rs₁) ← feedKBytes cfg s l
    let (s, rs₂) ← feedKBytes cfg s r
    pure (s, rs₁ ++ rs₂)

/-- Read measured text leaf by leaf. Its LF cache is not used: LF inside quotes is data. -/
def parseKLBytes (cfg : Config) (t : KLBytes) : Except Error (List Record) := do
  let (s, rs) ← feedKBytes cfg .init t.toBytes
  let last ← finish cfg s
  pure (rs ++ last.toList)

end Silmaril.Formats.Delimited
