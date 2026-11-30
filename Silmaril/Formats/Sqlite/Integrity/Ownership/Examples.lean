module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! # Stock files replayed through the ownership rule

`data/owned.db` and `data/ptrmap.db` were written by the pinned SQLite 3.54.1
shell through ordinary SQL (generator and hashes in `data/README.md`). Both
give `ok` for `PRAGMA integrity_check` and `PRAGMA quick_check` natively.

The claims below were extracted from the bytes by a separate script (also in
`data/README.md`) that walks every b-tree from page 1 and the schema roots,
every spilled cell's overflow chain and the freelist. They are recorded here
as data, so nothing in this file depends on a pending traversal topic. The
`#guard`s check the landed header and freelist parsers against them; the
theorems are kernel-checked on the recorded frames and claims. -/
namespace Silmaril.Formats.Sqlite.Integrity.Ownership.Examples

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity.Ownership

def ownedFile : Bytes := ⟨include_bytes "data/owned.db"⟩
def ptrmapFile : Bytes := ⟨include_bytes "data/ptrmap.db"⟩

/-! ## `owned.db`: 66 pages, rollback journal, no auto-vacuum

Four trees (the schema, table `t` with interior pages, its index `tv` with
spilled keys on leaf and interior pages, table `u` with spilled blobs), 21
overflow chains (two of two pages) and a freelist of one trunk and 22 leaves:
20 + 23 + 23 = 66 pages. -/

def ownedFrame : Frame where
  header := {
    pageSize := 512, writeVersion := 1, readVersion := 1, reserved := 0, changeCounter := 6,
    rawPageCount := 66, freelistTrunk := 51, freelistCount := 23, schemaCookie := 3,
    schemaFormat := 4, cacheSize := 0, largestRoot := 0, encoding := .utf8, userVersion := 0,
    incrementalVacuum := false, applicationId := 0, versionValidFor := 6,
    sqliteVersion := 3054001 }
  pageCount := 66

def ownedFreelist : FreelistClaim :=
  ⟨[51], [53, 58, 64, 65, 66, 59, 33, 35, 37, 36, 38, 40, 39, 41, 44, 42, 43, 45, 47, 46, 48, 34]⟩

def ownedClaims : Claims where
  trees := [⟨1, []⟩, ⟨2, [7, 8, 9, 15, 19, 23, 28, 31]⟩, ⟨3, [5, 6, 11, 26]⟩,
    ⟨4, [49, 50, 54, 57]⟩]
  chains := [⟨3, [10]⟩, ⟨3, [24]⟩, ⟨11, [12]⟩, ⟨11, [13]⟩, ⟨11, [14]⟩, ⟨11, [16]⟩, ⟨11, [17]⟩,
    ⟨11, [18]⟩, ⟨11, [20]⟩, ⟨11, [21]⟩, ⟨11, [22]⟩, ⟨26, [25]⟩, ⟨26, [27]⟩, ⟨26, [29]⟩,
    ⟨26, [30]⟩, ⟨26, [32]⟩, ⟨50, [52]⟩, ⟨54, [55]⟩, ⟨57, [56]⟩, ⟨57, [60, 61]⟩, ⟨57, [62, 63]⟩]
  freelist := ownedFreelist

-- The landed parsers agree with the recorded frame and freelist.
#guard (File.parse? ownedFile).map Frame.ofImage == some ownedFrame
#guard ((File.parse? ownedFile).bind File.freelist?).map FreelistClaim.ofFile == some ownedFreelist
#guard scan ownedFrame ownedClaims == []
#guard classify ownedFrame ownedClaims == .owned
#guard ownedClaims.pages.length == 66

theorem owned_exact : Exact ownedFrame ownedClaims :=
  (scan_eq_nil_iff _ _).mp (by decide +kernel)

theorem owned_classify : classify ownedFrame ownedClaims = .owned := by decide +kernel

/-! ## `ptrmap.db`: 32 pages, incremental auto-vacuum

Page 2 is the pointer-map page, owned by nothing. Three trees, six overflow
chains and a freelist of one trunk and 14 leaves claim the other 31 pages.
Ownership is exact, but the verdict is `unsupported`: the pointer-map
entries themselves are not checked here. -/

def ptrmapFrame : Frame where
  header := {
    pageSize := 512, writeVersion := 1, readVersion := 1, reserved := 0, changeCounter := 5,
    rawPageCount := 32, freelistTrunk := 18, freelistCount := 15, schemaCookie := 2,
    schemaFormat := 4, cacheSize := 0, largestRoot := 4, encoding := .utf8, userVersion := 0,
    incrementalVacuum := true, applicationId := 0, versionValidFor := 5,
    sqliteVersion := 3054001 }
  pageCount := 32

def ptrmapFreelist : FreelistClaim :=
  ⟨[18], [20, 21, 22, 23, 24, 25, 28, 27, 26, 29, 31, 30, 32, 19]⟩

def ptrmapClaims : Claims where
  trees := [⟨1, []⟩, ⟨3, [7, 8, 9, 15]⟩, ⟨4, [5, 6, 11]⟩]
  chains := [⟨4, [10]⟩, ⟨11, [12]⟩, ⟨11, [13]⟩, ⟨11, [14]⟩, ⟨11, [16]⟩, ⟨11, [17]⟩]
  freelist := ptrmapFreelist

#guard (File.parse? ptrmapFile).map Frame.ofImage == some ptrmapFrame
#guard ((File.parse? ptrmapFile).bind File.freelist?).map FreelistClaim.ofFile ==
  some ptrmapFreelist
#guard scan ptrmapFrame ptrmapClaims == []
#guard classify ptrmapFrame ptrmapClaims == .unsupported .pointerMapEntries

theorem ptrmap_pointerMap : (List.range' 1 32).filter ptrmapFrame.pointerMap = [2] := by decide

theorem ptrmap_exact : Exact ptrmapFrame ptrmapClaims :=
  (scan_eq_nil_iff _ _).mp (by decide +kernel)

/-! ## Each diagnostic on a variation of the recorded claims

Only the claim lists change; no file bytes are edited. -/

-- One root listed for two schema objects: the same role repeated across roots.
#guard scan ownedFrame { ownedClaims with trees := ownedClaims.trees ++ [⟨4, []⟩] } ==
  [.secondReference 4]
-- Two chains sharing a page: the same role repeated across chains.
#guard scan ownedFrame { ownedClaims with chains := ownedClaims.chains ++ [⟨50, [52]⟩] } ==
  [.secondReference 52]
-- A freelist leaf also claimed as overflow: two roles on one page.
#guard scan ownedFrame { ownedClaims with chains := ownedClaims.chains ++ [⟨2, [53]⟩] } ==
  [.secondReference 53]
-- A link past the last page, and to page 0.
#guard scan ownedFrame { ownedClaims with chains := ownedClaims.chains ++ [⟨2, [67, 0]⟩] } ==
  [.invalidPage 67, .invalidPage 0]
-- Dropping the freelist leaves its pages never used.
#guard scan ownedFrame { ownedClaims with freelist := ⟨[51], [53]⟩ } ==
  [58, 64, 65, 66, 59, 33, 35, 37, 36, 38, 40, 39, 41, 44, 42, 43, 45, 47, 46, 48, 34].mergeSort.map
    .neverUsed
-- Claiming the pointer-map page.
#guard scan ptrmapFrame { ptrmapClaims with chains := ptrmapClaims.chains ++ [⟨4, [2]⟩] } ==
  [.pointerMapReferenced 2]
#guard classify ptrmapFrame { ptrmapClaims with chains := ptrmapClaims.chains ++ [⟨4, [2]⟩] } ==
  .invalid [.pointerMapReferenced 2]

/-! ## The lock-byte page

A file must exceed 1 GiB to reach it, so this frame is abstract: 65536-byte
pages put `PENDING_BYTE` on page 16385. Leaving it unclaimed is correct;
claiming it is a second reference, as in stock. -/

def bigFrame : Frame :=
  { ownedFrame with
    header := { ownedFrame.header with pageSize := 65536, rawPageCount := 16386 }
    pageCount := 16386 }

def bigClaims (extra : List Nat) : Claims :=
  ⟨[⟨1, (List.range' 2 16383) ++ [16386] ++ extra⟩], [], ⟨[], []⟩⟩

example : bigFrame.lockPage = 16385 := by decide
#guard scan bigFrame (bigClaims []) == []
#guard scan bigFrame (bigClaims [16385]) == [.secondReference 16385]

/-! ## The lock page at a pointer-map candidate

With 1024-byte pages and 250 reserved bytes the pointer-map stride is
774 / 5 + 1 = 155. `(1048577 - 2) % 155 = 0`, so the candidate for the lock
page's group is the lock page itself, and `ptrmapPageno` moves it to the next
page (`ret++`, line 73798). This frame is abstract and auto-vacuum. -/

def skipFrame : Frame :=
  { ownedFrame with
    header := { ownedFrame.header with
      pageSize := 1024, reserved := 250, largestRoot := 3, rawPageCount := 1048600 }
    pageCount := 1048600 }

def skipClaims (extra : List Nat) : Claims :=
  ⟨[⟨1, ((List.range' 2 1048599).filter fun page => !decide (skipFrame.Reserved page)) ++
    extra⟩], [], ⟨[], []⟩⟩

example : skipFrame.lockPage = 1048577 := by decide
#guard skipFrame.Admitted
#guard !skipFrame.pointerMap 1048577 && skipFrame.pointerMap 1048578
#guard scan skipFrame (skipClaims []) == []
#guard classify skipFrame (skipClaims []) == .unsupported .pointerMapEntries
#guard scan skipFrame (skipClaims [1048578]) == [.pointerMapReferenced 1048578]
#guard scan skipFrame (skipClaims [1048577]) == [.secondReference 1048577]

end Silmaril.Formats.Sqlite.Integrity.Ownership.Examples
