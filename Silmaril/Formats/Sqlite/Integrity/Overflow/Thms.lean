module
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Overflow

/-! # Spilled payloads: what is proved

- The reader is exact: `readChain?_sound`, `readChain?_complete`;
  `readPayload?_eq_some_iff`.
- A chain is determined by its first page and has exactly
  `ceil (remaining / (usable - 4))` pages, all in range and all distinct.
  So it consumes at most `pageCount` pages: `chainAt_nodup`,
  `chainAt_length`, `chainAt_length_le_pageCount`.
- A spilled payload's local part lies between `minLocal` and `maxLocal`. Its
  remainder modulo `usable - 4` decides the split: `localSize_cases`.
- `classify` gives `admitted`, `invalid` or `unsupported` exactly as stated:
  `classify_admitted_iff`, `classify_invalid_iff` and
  `classify_unsupported_iff`; per cell, `classifyCell_*_iff`, and
  `readCell?_eq_some_iff` for the ungated reader. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Overflow

open Silmaril.Formats.Sqlite

section Chain
variable {file : File.View} {g : Geometry} {page remaining : Nat} {pages : List Nat}
  {bytes : List UInt8}

theorem readChain?_sound {fuel : Nat}
    (h : readChain? file g fuel page remaining = some (pages, bytes)) :
    ChainAt file g page remaining pages bytes :=
  Proofs.Formats.Sqlite.Integrity.Overflow.readChain?_sound h

/-- Any fuel at least the chain's length suffices. -/
theorem readChain?_complete {fuel : Nat} (h : ChainAt file g page remaining pages bytes)
    (hfuel : pages.length ≤ fuel) : readChain? file g fuel page remaining = some (pages, bytes) :=
  Proofs.Formats.Sqlite.Integrity.Overflow.readChain?_complete h hfuel

/-- The chain has `ceil (remaining / (usable - 4))` pages, `checkList`'s `N`. -/
theorem chainAt_length (h : ChainAt file g page remaining pages bytes) (hc : 0 < g.content) :
    pages.length = (remaining + g.content - 1) / g.content :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_length h hc

theorem chainAt_bytes_length (h : ChainAt file g page remaining pages bytes) :
    bytes.length = remaining :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_bytes_length h

theorem chainAt_range (h : ChainAt file g page remaining pages bytes) :
    ∀ q ∈ pages, InRange g q :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_range h

/-- The visited pages depend only on the first page, not on the count. -/
theorem chainAt_pages_eq (h : ChainAt file g page remaining pages bytes)
    {remaining' : Nat} {pages' : List Nat} {bytes' : List UInt8}
    (h' : ChainAt file g page remaining' pages' bytes') : pages = pages' :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_pages_eq h h'

theorem chainAt_unique (h : ChainAt file g page remaining pages bytes)
    {pages' : List Nat} {bytes' : List UInt8}
    (h' : ChainAt file g page remaining pages' bytes') : pages = pages' ∧ bytes = bytes' :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_unique h h'

/-- A chain never revisits a page: within one chain, `checkRef`'s
"2nd reference" cannot arise. -/
theorem chainAt_nodup (h : ChainAt file g page remaining pages bytes) : pages.Nodup :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_nodup h

theorem chainAt_length_le_pageCount (h : ChainAt file g page remaining pages bytes) :
    pages.length ≤ g.pageCount :=
  Proofs.Formats.Sqlite.Integrity.Overflow.chainAt_length_le_pageCount h

end Chain

section Split
variable {kind : PayloadKind} {usable length : Nat}

theorem minLocal_le_maxLocal (kind : PayloadKind) (usable : Nat) :
    minLocal usable ≤ kind.maxLocal usable :=
  Proofs.Formats.Sqlite.Integrity.Overflow.minLocal_le_maxLocal kind usable

theorem minLocal_le_localSize (h : kind.maxLocal usable < length) :
    minLocal usable ≤ localSize kind usable length :=
  Proofs.Formats.Sqlite.Integrity.Overflow.minLocal_le_localSize h

theorem localSize_le_maxLocal (h : kind.maxLocal usable < length) :
    localSize kind usable length ≤ kind.maxLocal usable :=
  Proofs.Formats.Sqlite.Integrity.Overflow.localSize_le_maxLocal h

/-- A spilled payload keeps either `minLocal + (length - minLocal) % (usable - 4)`
bytes, leaving a multiple of `usable - 4` to spill (every overflow page full), or,
when that would exceed `maxLocal`, exactly `minLocal`. -/
theorem localSize_cases (h : kind.maxLocal usable < length) :
    (localSize kind usable length =
        minLocal usable + (length - minLocal usable) % (usable - 4) ∧
      (length - localSize kind usable length) % (usable - 4) = 0) ∨
    (localSize kind usable length = minLocal usable ∧
      kind.maxLocal usable < minLocal usable + (length - minLocal usable) % (usable - 4)) :=
  Proofs.Formats.Sqlite.Integrity.Overflow.localSize_cases h

end Split

section Payload
variable {file : File.View} {g : Geometry} {page : File.View} {kind : PayloadKind}
  {payloadAt length : Nat} {payload : Payload}

/-- The reader is exact for the statement (`0 < usable - 4` holds on supported
geometry). -/
theorem readPayload?_eq_some_iff (hc : 0 < g.content) :
    readPayload? file g page kind payloadAt length = some payload ↔
      PayloadAt file g page kind payloadAt length payload :=
  Proofs.Formats.Sqlite.Integrity.Overflow.readPayload?_eq_some_iff hc

theorem payloadAt_unique {payload' : Payload}
    (h : PayloadAt file g page kind payloadAt length payload)
    (h' : PayloadAt file g page kind payloadAt length payload') : payload = payload' :=
  Proofs.Formats.Sqlite.Integrity.Overflow.payloadAt_unique h h'

theorem payloadAt_bytes_length (h : PayloadAt file g page kind payloadAt length payload) :
    payload.bytes.length = length :=
  Proofs.Formats.Sqlite.Integrity.Overflow.payloadAt_bytes_length h

/-- The consumed pages are distinct, in range, and at most `pageCount`. They are
what a later global ownership rule counts. -/
theorem payloadAt_pages (h : PayloadAt file g page kind payloadAt length payload) :
    payload.pages.Nodup ∧ (∀ q ∈ payload.pages, InRange g q) ∧
      payload.pages.length ≤ g.pageCount :=
  Proofs.Formats.Sqlite.Integrity.Overflow.payloadAt_pages h

/-- The number of consumed pages is `integrity_check`'s expected `nPage`. -/
theorem payloadAt_pages_length (h : PayloadAt file g page kind payloadAt length payload)
    (hc : 0 < g.content) :
    payload.pages.length =
      if length ≤ kind.maxLocal g.usable then 0
      else overflowPages g.usable length (localSize kind g.usable length) :=
  Proofs.Formats.Sqlite.Integrity.Overflow.payloadAt_pages_length h hc

/-- The cell's on-page bytes end inside the usable prefix, at the end of the
local payload plus, when it spills, the four-byte first-page pointer. -/
theorem payloadAt_stop (h : PayloadAt file g page kind payloadAt length payload) :
    payload.stop ≤ g.usable ∧
      payload.stop = payloadAt + (if length ≤ kind.maxLocal g.usable then length
        else localSize kind g.usable length + 4) :=
  Proofs.Formats.Sqlite.Integrity.Overflow.payloadAt_stop h

end Payload

section Verdict
variable {file : File.View} {g : Geometry} {page : File.View} {kind : PayloadKind}
  {payloadAt length : Nat}

theorem classify_admitted_iff {payload : Payload} :
    classify file g page kind payloadAt length = .admitted payload ↔
      Supported g length ∧ PayloadAt file g page kind payloadAt length payload :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classify_admitted_iff

theorem classify_invalid_iff :
    classify file g page kind payloadAt length = .invalid ↔
      Supported g length ∧ ∀ payload, ¬ PayloadAt file g page kind payloadAt length payload :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classify_invalid_iff

theorem classify_unsupported_iff :
    (∃ gap, classify file g page kind payloadAt length = .unsupported gap) ↔
      ¬ Supported g length :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classify_unsupported_iff

end Verdict

section Cell
variable {file : File.View} {g : Geometry} {page : File.View} {form : CellForm} {offset : Nat}

/-- The ungated cell reader is `payloadSite?` followed by `PayloadAt`. -/
theorem readCell?_eq_some_iff {payload : Payload} (hc : 0 < g.content) :
    readCell? file g page form offset = some payload ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        PayloadAt file g page form.kind payloadAt length payload :=
  Proofs.Formats.Sqlite.Integrity.Overflow.readCell?_eq_some_iff hc

theorem classifyCell_eq_none_iff :
    classifyCell file g page form offset = none ↔ payloadSite? page form offset = none :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classifyCell_eq_none_iff

theorem classifyCell_admitted_iff {payload : Payload} :
    classifyCell file g page form offset = some (.admitted payload) ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        Supported g length ∧ PayloadAt file g page form.kind payloadAt length payload :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classifyCell_admitted_iff

theorem classifyCell_invalid_iff :
    classifyCell file g page form offset = some .invalid ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        Supported g length ∧
          ∀ payload, ¬ PayloadAt file g page form.kind payloadAt length payload :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classifyCell_invalid_iff

theorem classifyCell_unsupported_iff :
    (∃ gap, classifyCell file g page form offset = some (.unsupported gap)) ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        ¬ Supported g length :=
  Proofs.Formats.Sqlite.Integrity.Overflow.classifyCell_unsupported_iff

end Cell

/-- The local bounds agree with the `Integrity` model's `LeafKind.maxLocal`. -/
theorem maxLocal_ofLeafKind (kind : LeafKind) (usable : Nat) :
    (PayloadKind.ofLeafKind kind).maxLocal usable = kind.maxLocal usable := by
  cases kind <;> rfl

end Silmaril.Formats.Sqlite.Integrity.Overflow
