# SQLite integrity: global page ownership

Every page in `1..pageCount` of a SQLite database belongs to exactly one
b-tree, overflow chain or the freelist, unless the format reserves it: the
lock-byte page, or a pointer-map page of an auto-vacuum file. Reserved pages
belong to nothing. This topic states that rule declaratively, gives an
executable scan proved exact for it, and replays two stock files through it.

It consumes **explicit typed claims**: the pages of each tree, of each
overflow chain and of the freelist. Extracting them from a file is a premise
of the later integration ("Composition contract" below). This topic does not
traverse b-trees, so it depends on no pending topic (#6367 interior pages,
#6372 overflow chains). It imports only the landed `File/Defs` (header
fields, lock page, pointer-map placement, freelist parser) and changes no
existing module.

## Pinned semantics

The reference is SQLite 3.54.1, amalgamation
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`
(`corpus/sqlite/upstream.sha256`), `SQLITE_SOURCE_ID` at line 472 naming
check-in
[`555e07ef33f69a09…`](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
Line numbers refer to that file.

| SQLite 3.54.1 | Line | Here |
|---|---|---|
| `checkRef`: "invalid page number %u" (`iPage>nCkPage \|\| iPage==0`) | 83449–83451 | `Diagnostic.invalidPage`, `mem_scan_invalidPage` |
| `checkRef`: "2nd reference to page %u" | 83453–83455 | `Diagnostic.secondReference`, `mem_scan_secondReference` |
| `nCkPage = btreePagecount(pBt)` | 83968 | `Frame.pageCount` (`File.Image.pageCount`) |
| `PENDING_BYTE_PAGE` marked referenced before any traversal | 83990–83991 | `initialMarks`; `Frame.Reserved` (lock page) |
| `PENDING_BYTE_PAGE`, default `sqlite3PendingByte = 0x40000000` | 72295, 24484 | `File.Header.lockPage` (landed) |
| `ptrmapPageno`, `PTRMAP_ISPAGE` (skips the lock page) | 73790–73802, 72314 | `File.pointerMapPage`, `File.Header.isPointerMapPage` (landed); `lockPage_not_pointerMap` |
| Freelist: `checkList(…, 1, aData[32], aData[36])` | 83993–83999 | `Claims.freelist`; `freelist?_claim` |
| `checkList`: trunk `checkRef`, leaf `checkRef` | 83508, 83534 | trunk and leaf claims |
| `checkTreePage`: `checkRef(iPage)` per tree page | 83670 | `TreeClaim` |
| `checkTreePage` → `checkList(…, 0, pgnoOvfl, nPage)` | 83790 | `ChainClaim` |
| Sweep: "Page %u: never used" | 84056–84059 | `Diagnostic.neverUsed`, `mem_scan_neverUsed` |
| Sweep: "Page %u: pointer map referenced" | 84060–84063 | `Diagnostic.pointerMapReferenced`, `mem_scan_pointerMapReferenced` |
| `checkPtrmap` (entry contents), "max rootpage … disagrees", "incremental_vacuum enabled with a max rootpage of zero" | 83467–83489, 84005–84022 | not modelled: `Gap.pointerMapEntries` |

## Layout

| Module | Contents |
|---|---|
| `Ownership/Defs.lean` | `Frame`, `Frame.Reserved`, `Frame.unreserved`; `TreeClaim`, `ChainClaim`, `FreelistClaim`, `Claims`, `Role`, `Claim`, `Claims.entries`, `Claims.pages`; the rule `Exact`; `Diagnostic`, `scan`; `Frame.Admitted`, `Gap`, `Verdict`, `classify` |
| `Ownership/Thms.lean` | the theorems below, each pointing at its proof |
| `Ownership/Examples.lean` | the stock fixtures: parser cross-checks (`#guard`), kernel-checked `Exact`, and one variation per diagnostic |
| `Ownership/data/` | `owned.db`, `ptrmap.db`, generator and claim extractor |
| `Proofs/…/Ownership/Scan.lean` | the bitmap invariant and the diagnostic characterizations |
| `Proofs/…/Ownership/Exact.lean` | permutation form, unique owner, verdicts |
| `Proofs/…/Ownership/Freelist.lean` | the `File.freelistAux?` invariant |

## The rule

`Exact frame claims` has four fields, over `claims.pages` (every claimed page,
with repeats):

- `inBounds`: every claimed page is in `1..pageCount`;
- `exclusive`: `claims.pages.Nodup`. This is role-blind, so it rules out a
  tree page that is also an overflow page, and also a repeat within one role:
  two schema rows with the same root page, two chains through one page, or a
  page listed twice on the freelist;
- `unreserved`: no claimed page is the lock-byte page or a pointer-map page;
- `complete`: every unreserved page in bounds is claimed.

Equivalently, `claims.pages` is a permutation of `frame.unreserved`
(`exact_iff_perm`). Every unreserved page then has an owner
(`Exact.owner_exists`), and two claims on one page are the same claim
(`Exact.owner_unique`).

## The scan, and how it matches stock

`scan` is SQLite's procedure: a bitmap of `pageCount + 1` entries with the lock
page pre-marked, one `checkRef` per claimed page, then the sweep over
`1..pageCount`. It is linear in the claims plus the page count. Its
diagnostics are characterized exactly (`Thms.lean`):

| Diagnostic | Emitted exactly when |
|---|---|
| `invalidPage p` | `p` is claimed and `p = 0 ∨ pageCount < p` |
| `secondReference p` | `p` in bounds and claimed at least twice, or `p` is the lock page and claimed at all |
| `neverUsed p` | `p` in bounds, unreserved, unclaimed |
| `pointerMapReferenced p` | `p` in bounds, a pointer-map page, claimed |

`scan_eq_nil_iff : scan frame claims = [] ↔ Exact frame claims` follows.

**Scope-level match, not message equivalence.** Stock emits these four
classes for the same page conditions *when its traversal visits each claimed
page once*. Here every claim is supplied up front. Stock differs in three ways:

- It prunes. `checkTreePage` returns at a page `checkRef` rejects without
  reading it (83670), and `checkList` stops a chain or freelist there (83508).
  So on a corrupt file stock may never visit pages a full extraction would
  claim, and may then report them "never used" instead.
- It caps messages at `mxErr` (default 100) and orders them by traversal.
- It reports chain and freelist length mismatches ("size is %u but should be
  %u", 83555–83558) and "freelist leaf count too big" (83524). These are
  properties of extraction (`File.freelist?` rejects both). The page
  ownership rule does not cover them.

Only the clean verdict is claimed exact: on complete claims, `scan` is empty
exactly when stock's ownership checks report nothing.

## Verdicts: admission versus corruption

`classify frame claims` returns `owned`, `invalid diagnostics` or
`unsupported gap`:

1. If `¬ frame.Admitted`, it returns `unsupported .geometry`. Admitted means
   a legal page size, `reserved ≤ pageSize`, at least 480 usable bytes and
   `pageCount ≤ 4294967294`. `File.parse?` already enforces each of these.
2. Otherwise, a nonempty scan is `invalid` with exactly the scan's
   diagnostics (`classify_invalid_iff`). This holds in auto-vacuum files too,
   since every one of these diagnostics is also a stock error there.
3. A clean scan is `owned` without auto-vacuum (`classify_owned_iff`). With
   auto-vacuum it is `unsupported .pointerMapEntries`
   (`classify_unsupported_iff`), because the entry checks are not modelled.

`unsupported` is never a disguised `invalid`. It is stricter than stock
only in refusing to pass an auto-vacuum file, and in refusing frames outside
`Admitted`, where stock would still run.

### Auto-vacuum pointer maps: supported and unsupported

- **Supported:** pointer-map placement (`File.pointerMapPage`, with the
  lock-page skip) and its ownership consequences. Pointer-map pages are
  excluded from `complete`, are never "never used", and give "pointer map
  referenced" when claimed. `ptrmap.db` exercises this: page 2 is the only
  pointer-map page, ownership is `Exact`, and claiming page 2 is `invalid`.
- **Unsupported:** the five-byte entries (`checkPtrmap`: root, free page,
  first and next overflow, b-tree child, 83467–83489 and its callers), the
  largest-root header check (84005–84016), and the
  incremental-vacuum-with-zero-root check (84017–84021). The last is
  rejected by `File.parseHeader?` already. A clean auto-vacuum file is
  therefore `unsupported`, never `owned`.

## The freelist from the landed parser

`freelist?_claim` takes `File.freelist? image = some fl` (the landed parser,
not reimplemented here) and shows that `FreelistClaim.ofFile fl` is a sound
part of a claim:

- its trunks and leaves are distinct, in `2..pageCount` and unreserved;
- there are `freelistCount` of them;
- **trunk-to-leaf completeness**: every leaf listed on every parsed trunk is
  claimed as a freelist leaf;
- every claimed leaf is listed on one of the trunks.

The parser returns `none` (no claim) where stock would report a corrupt
freelist, for example for a bad count, an out-of-range link or a cycle. That
is an extraction failure, not an ownership verdict.

## Composition contract

A later integration that turns this into a file-level ownership verdict must
establish these premises. They are not proved here:

1. **Frame.** `Frame.ofImage image` for the `File.Image` the decoder
   accepted, so that `pageCount` is SQLite's `nCkPage`.
2. **Full root traversal.** `Claims.trees` has one `TreeClaim` per root in
   stock's `aRoot` (147084–147094), in any order, with repeats kept. That
   is page 1 for `sqlite_schema` and the root of every rowid table and every
   index in the loaded schema. A WITHOUT ROWID table counts through its
   primary-key index, and views and virtual tables add nothing. Each claim's
   `pages` lists every page reached from that root through interior child
   pointers (left children and the right child), including any page reached
   twice. A full check is assumed: partial checks (`aRoot[0]==0`,
   `bPartial`) are not modelled.
3. **Role extraction.** `Claims.chains` has one `ChainClaim` per cell with a
   spilled payload, on table leaves, index leaves and index interiors, with
   the pages its links reach. `Claims.freelist` is
   `FreelistClaim.ofFile fl` for `File.freelist? image = some fl`.
   `freelist?_claim` partly justifies this: the claim is distinct, in
   bounds, unreserved, `freelistCount` pages, and complete from trunk to
   leaf. That `trunks` is exactly the chain `checkList` walks, from the
   header's `freelistTrunk` through each trunk's `next`, holds by the
   definition of `File.freelistAux?`. No theorem states it yet.
4. **Termination before claims.** The extraction must succeed (finite links,
   readable pages) before `scan` runs. If it fails, the result is no claim,
   never `invalid`.
5. **Auto-vacuum.** Until pointer-map entries are modelled, an auto-vacuum
   file can be `invalid` but not `owned`.

Under 1–3 the claims are exactly the page references stock's
`checkRef` sees on a clean file. So `classify … = .owned` stands in for
"stock's ownership checks report nothing". The existing
`Integrity.Ownership` rule (`Physical/Defs.lean`, roots only, no freelist) is
the special case of single-page trees, no chains and an empty freelist, and
only when no lock-byte or pointer-map page is in range, since that rule has
no reserved-page exclusion. This topic does not rewire it. Note that
`Silmaril.Formats.Sqlite.Integrity.Ownership` now names both that `def` and
this topic's namespace. That is legal, but avoid opening both together.

## Fixtures

Both files were written by the pinned 3.54.1 shell through ordinary SQL, with
512-byte pages. Natively, `integrity_check` and `quick_check` both return
`ok`. Hashes and the generator are in `data/README.md`.

| File | Pages | Trees | Chains | Freelist | Reserved | Verdict |
|---|---|---|---|---|---|---|
| `owned.db` | 66 | 4 (20 pages, with interior pages) | 21 (23 pages) | 1 trunk + 22 leaves | none in range | `owned` |
| `ptrmap.db` | 32 | 3 (12 pages) | 6 (6 pages) | 1 trunk + 14 leaves | page 2 (pointer map) | `unsupported .pointerMapEntries` |

A separate Python script (`data/README.md`) extracted the claims, and
`Examples.lean` records them as data. In `Examples.lean`:

- `#guard`s check that `File.parse?` gives the recorded frame and that
  `File.freelist?` gives the recorded freelist;
- `owned_exact`, `owned_classify` and `ptrmap_exact` are kernel-checked
  (`decide +kernel` on the scan, then `scan_eq_nil_iff`);
- one variation of the recorded claims per diagnostic: a root listed
  twice, a page shared by two chains, a freelist leaf also claimed as
  overflow, out-of-range links, a dropped freelist, a claimed pointer-map
  page. Only claim lists change; no file is edited. A 65536-byte-page frame
  shows the lock page (16385) unclaimed and clean, and claimed as a second
  reference. A second abstract auto-vacuum frame (1024-byte pages, 250
  reserved bytes, so the pointer-map stride is 155) has its pointer-map
  candidate at the lock page 1048577. It pins `ptrmapPageno`'s skip: the lock
  page is not a pointer-map page, page 1048578 is, and the sweep is clean.

## Commands

```
lake build --wfail Silmaril.Formats.Sqlite.Integrity.Ownership.Thms \
  Silmaril.Formats.Sqlite.Integrity.Ownership.Examples
scripts/check-layout.sh
```

Axioms: at most `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorry`, `native_decide`, `axiom` or `implemented_by`.
