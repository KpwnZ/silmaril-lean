# SQLite write-ahead log: format, recovery and reader snapshots

This topic reads a SQLite `-wal` file the way SQLite 3.54.1's WAL-index
recovery does. It parses the header and frames, checks the frame chain
(endianness, rolling checksum, salts, frame boundaries), finds the last valid
commit and its database size, and names the ignored tail. Over a separately
supplied checkpoint base image, it gives a reader's snapshot at a chosen
commit point. Recovery is proved sound and complete against declarative
predicates. Four stock-generated scenarios check the snapshot byte for byte
against stock SQLite's own checkpoint.

## Pinned sources

* **Source.** The vendored amalgamation
  `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256
  `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`
  (`corpus/sqlite/upstream.sha256`). Its `SQLITE_SOURCE_ID` (line 472) names
  check-in
  [`555e07ef33f69a09…`](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
* **Documentation.** `fileformat2.html` §4 ("The Write-Ahead Log", §4.1–4.5)
  from the release documentation archive
  [`sqlite-doc-3540100.zip`](https://sqlite.org/2026/sqlite-doc-3540100.zip):
  archive SHA-256
  `e9f634ac28a4c7b48f5c389e4b08c039654ec1487512092b330ccfcfdc0816e0`,
  `fileformat2.html` SHA-256
  `905067afacc30583c9ee86778b532094cc1830c7ec7b5f019bcfd2eb9ded97a2`. Online
  copy: <https://sqlite.org/fileformat2.html#the_write_ahead_log>.

Where the two differ, the source decides. The documentation's frame-validity
rule leaves out three checks that the source makes: a nonzero page number, the
page-size range, and the version check.

| SQLite 3.54.1 (`sqlite3.c`)                                    | Line          | Here                                   |
|----------------------------------------------------------------|---------------|----------------------------------------|
| WAL file format comment (header, frame header, validity, checksum) | 66888–66970 | `Header`, `Header.read`, frame fields, `FrameValid` |
| Reader algorithm comment                                       | 66972–66990   | `latest`, `Snapshot.page?`             |
| `WAL_MAX_VERSION` = 3007000                                    | 67149         | `formatVersion`                        |
| `WAL_FRAME_HDRSIZE`, `WAL_HDRSIZE`, `WAL_MAGIC`, `walFrameOffset` | 67349–67372 | `frameHeaderSize`, `headerSize`, `walMagic`, `frameOffset` |
| `walChecksumBytes` (native vs byte-swapped words)              | 67760         | `checksum`, `word`, `Header.bigEndian` |
| `walEncodeFrame` (writer side: what is summed, what is stored) | 67873         | `frameSum`, `storedSum`                |
| `walDecodeFrame`: salts (67919), page number ≠ 0 (67926), checksum | 67904     | `FrameValid`, `frameOk`                |
| `walIndexRecover`: `nSize>WAL_HDRSIZE`                         | 68325         | `Recovery.absent`                      |
| magic, power-of-two page size 512..`SQLITE_MAX_PAGE_SIZE` (14995) | 68351      | `headerOk`, `validPageSize`            |
| header checksum, then version → `SQLITE_CANTOPEN`              | 68364, 68376  | `headerOk`, `Recovery.ignored`/`cantOpen` |
| `iLastFrame = (nSize - WAL_HDRSIZE) / szFrame`                 | 68393         | `frameCount`, `partialBytes`           |
| frame loop: stop at first invalid (68415), commit sets `mxFrame`, `nPage` (68420) | 68400–68428 | `scan`, `MaxValidPrefix`, `LastCommit`, `Log.dbSize` |
| `pagerPagecount`: WAL size, else file size rounded up          | 62292         | `Snapshot.size`                        |
| `walFindFrame`: last frame ≤ the reader's `mxFrame`            | 70479         | `latest`                               |
| `sqlite3WalDbsize`                                             | 70636         | `Snapshot.size`                        |

## Layout

| Module                                         | Contents |
|------------------------------------------------|----------|
| `Wal/Defs.lean`                                | Bytes and words, `checksum` and `checksumWords`, `Header`, frame fields, the declarative predicates (`FrameValid`, `ValidPrefix`, `MaxValidPrefix`, `CommitPoint`, `LastCommit`), `scan` and `recover`, `Log.tail`, `Snapshot`, `InLog`, `BaseCovers`, `Snapshot.Coherent`, `Snapshot.trimmed` |
| `Wal/Thms.lean`                                | The statements below |
| `Proofs/Formats/Sqlite/Wal/Recovery.lean`      | Checksum list form; scan invariant; recovery classification |
| `Proofs/Formats/Sqlite/Wal/Snapshot.lean`      | `latest`; prefix agreement; truncation |
| `Proofs/Formats/Sqlite/Wal/Coherent.lean`      | `Snapshot.Coherent`: bounds, recovery, byte-range overlay, trimming |
| `Wal/Fixtures/Examples.lean`, `Wal/Fixtures/data/` | Stock fixtures and `#guard` checks |

The modules import only Lean core (the fixtures also import
`Silmaril.Data.IncludeBytes`). They do not touch `File`, `Integrity` or any
umbrella import. Lake's `Silmaril.Formats.+` glob already covers them.

## What is proved (`Thms.lean`)

Here *frame `k` is valid* (`FrameValid`) means: `1 ≤ k ≤ frameCount`, the
salts match the header, the page number is nonzero, and the stored checksum is
`sumAfter k`, the rolling checksum seeded by the header checksum. Every
theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

* `checksum_eq_checksumWords`: the executable `checksum` is the documented
  algorithm (§4.2) applied to the file's words in pairs.
* **Classification, complete.** `recover b` is `absent` iff `b.size ≤ 32`. It
  is `ignored` iff the header fails the magic, page-size or checksum check. It
  is `cantOpen` iff the header passes those checks but the version is not
  3007000. In every other case it is a `log` (`recover_log_complete`).
* **Soundness.** `recover_log_sound`: a log's `validFrames` is the maximal
  valid prefix, and its `lastCommit` is the greatest commit point: the empty
  log, or a commit frame that ends a valid prefix. Its `dbSize` is that
  frame's size field. Both are unique (`maxValidPrefix_unique`,
  `lastCommit_unique`). `lastCommit_le_validFrames` and
  `uncommitted_not_commit` say that the valid frames after the last commit
  are not commits.
* **Snapshot lookup.** `latest_some_iff` and `latest_none_iff`: page `p` at
  mark `m` comes from the last frame `k ≤ m` naming `p`; otherwise from the
  base image.
* **Ignored tails are ignored.** `snapshot_size_agree`,
  `snapshot_page?_agree` and `snapshot_image?_agree` are stated for any end
  mark `m`. If two WAL files agree on their first `frameEnd m` bytes, their
  snapshots at `m` agree on the size, on every page and on the whole image.
  Later transactions, uncommitted or invalid frames, and torn bytes after the
  mark cannot change what that reader sees.
* **Truncation.** `recover_truncate`: when a WAL is cut right after its last
  commit frame, recovery finds the same header, last commit and database size,
  and the valid prefix ends exactly there.

### Coherent reader parameters

`Snapshot` accepts any header, end mark and base image. `Snapshot.Coherent`
is the condition that ties them to the bytes:

* the WAL holds a whole header, the snapshot's header is `Header.read` of it,
  and it passes `headerOk` and the version check;
* the mark is a `CommitPoint` of those bytes. The empty mark `0` is allowed
  explicitly; older commit points are allowed too, not only the last one;
* `BaseCovers`: every page `1..size` that no frame up to the mark names
  (`InLog`, stated over frame numbers, not via `latest`) lies wholly in the
  base image, read with the header's page size. With the empty mark this
  forces the base to be a whole number of pages.

`BaseCovers` is about availability and size only. Provenance, that the base
is what a correct checkpoint of this WAL generation left behind, is not part
of it and not proved.

* `recover_snapshot_coherent`: a recovered log's snapshot is coherent, given
  the explicit premise `BaseCovers … base` (`Log.snapshot_size` restates its
  size as `dbSize` for a nonempty commit). Conversely
  `Snapshot.Coherent.eq_snapshot`: coherent parameters whose mark is the
  greatest commit point of a WAL longer than its header are recovery's. `Snapshot.Coherent.recover`: recovery
  of a coherent WAL is never `ignored` or `cantOpen`; it is `absent` only for
  a header-only file at mark 0, and otherwise the mark is at most the last
  commit, so a coherent reader never reads an ignored tail.
* **Bounds.** `Snapshot.Coherent.frameEnd_le`: every frame the snapshot reads
  lies within the WAL, so no WAL read of a coherent snapshot hits `byte`'s 0
  default, and `frameValid` says each of those frames is valid. Base reads
  are always guarded by `basePage` (a missing page is `none`); `BaseCovers`
  is what rules such `none`s out. Coherence is sufficient for these bounds,
  not necessary.
* **Overlay, stated independently.** `Snapshot.Coherent.page?_frame` and
  `page?_base` give each page `1..size` as a `ByteArray.extract` range: the
  page bytes of the last frame up to the mark that names it, or else the
  base's bytes for it. `InLog.exists_last` makes the two cases exhaustive,
  `page?_size` gives every page `1..size` with `pageSize` bytes,
  `page?_eq_none_iff` says there are no other `none`s, and `image?_size` says
  the image exists and has `size * pageSize` bytes. These do not mention
  `latest`, `framePage` or `basePage`.
* **No tail.** `Snapshot.Coherent.of_agree`: coherence depends only on the
  WAL bytes below the mark's frame end, so any file that agrees there (and
  reaches that far) is coherent with the same header, mark and base.
  `Snapshot.trimmed` cuts the WAL right after the mark.
  `Snapshot.Coherent.trimmed` keeps coherence, `trimmed_page?` and
  `trimmed_image?` keep what the reader sees, and `trimmed_frameCount` says
  the cut file holds exactly the frames up to the mark with no torn bytes.
  `recover_trimmed`: for any nonempty coherent mark, recovery of the cut file
  has that mark as its valid prefix and last commit, and `Log.tail` is empty.

There is no checked (`Bool`/`Except`) API for coherence; it is a `Prop`
premise.

### How far the claims go

* **Shared field decoders.** The declarative predicates (`FrameValid`,
  `CommitPoint`, `InLog`) and the executable scanner use the same field
  decoders: `Header.read`, `be32`, `word`, `checksum`, `frameOffset`,
  `pageNumber`, `commitSize`, `saltsMatch`, `storedSum`, `frameSum` and
  `sumAfter`. The soundness and completeness theorems check the loop
  structure (stop at the first invalid frame, keep the last commit), not the
  decoders. A wrong offset or byte order in a decoder would be wrong on both
  sides. The decoders are checked by the source line table above and by the
  stock fixtures, not by a proof against an independent byte layout.
* **Uncommon formats are conditional.** The theorems quantify over every
  input, so they cover big-endian checksum words (magic `0x377f0683`), page
  sizes other than 512 and the `cantOpen` version path. No stock fixture
  exercises these. For them the results hold only to the extent that the
  shared decoders match SQLite; no native verdict confirms them.
* **No engine implementation is claimed.** Nothing here implements or proves
  anything about the WAL-index (`-shm`), locking, read marks, or the
  checkpointer and its backfill. `Snapshot.Coherent` and `BaseCovers` are
  conditions on inputs that such an implementation would have to supply.

## Fixtures (`Fixtures/Examples.lean`)

Stock SQLite 3.54.1 wrote the files. It was the vendored amalgamation's shell,
built with `gcc -O1` and no options, on x86-64 Linux. The pages are 512 bytes
and automatic checkpoints are off. Each scenario stores the database and WAL
files, copied while the writing shell still held them open, together with
`*.checkpointed.db`: the file stock SQLite produced after it opened a copy of
that pair (with no `-shm`, so it rebuilt the index from the WAL alone) and ran
`PRAGMA wal_checkpoint(TRUNCATE)`.

| Scenario  | WAL frames | Valid | Last commit | dbSize | Tail                                      |
|-----------|-----------:|------:|------------:|-------:|-------------------------------------------|
| `commit`  | 4          | 4     | 4           | 2      | none                                      |
| `restart` | 14         | 1     | 1           | 7      | salt mismatch at frame 2 (old generation), 12 unread |
| `spill`   | 21         | 21    | 3           | 2      | 18 valid uncommitted frames (spilled, then rolled back) |
| `vacuum`  | 7          | 7     | 7           | 2      | none; the base image has 17 pages, the commit truncates to 2 |

For each scenario the guards check that `recover` gives these numbers, that
`Log.tail` gives this tail, and that the snapshot at the last commit, over the
copied database file, equals `*.checkpointed.db` byte for byte. Further
guards cover in-memory prefix truncations of stock WAL files: a torn final
frame in `commit` and `vacuum`, a header-only WAL, and `spill` cut right after
its last commit. Each WAL trimmed at its last commit (`Snapshot.trimmed`) gives
the same checkpoint and an empty tail, and `commit` trimmed at its older commit
point 3 (a commit frame inside the valid prefix; its uncovered page 1 is in
the one-page base) gives the same, present, image as untrimmed and recovers
with last commit 3 and an empty tail. These are evaluated `#guard`
checks, not kernel proofs.
Kernel evaluation of one fixture's recovery took about 150 s, which is too
slow for the library build. The generator, hashes and native verdicts are in
`Fixtures/data/README.md`.

## Not modelled: assumptions and open scope

The library separates the persistent format from engine state. These parts are
**inputs or open**, not proved:

* **Checkpoint base image.** `Snapshot.base` is any byte string.
  `BaseCovers` (part of `Snapshot.Coherent`) asks only that it holds the
  pages the log does not supply. The library does not claim that it is the
  database file that a correct checkpointer would leave behind, that backfill
  copied the right frames, or that the database and WAL page sizes agree.
  With an empty mark it reads the base with the WAL header's page size. A
  page that neither the log nor the base holds in full is `none`; SQLite
  zero-fills it. Coherent snapshots have no such pages.
* **Reader end mark.** `Snapshot.mark` is an input. SQLite takes it from the
  WAL-index header (`mxFrame`) at the start of a read transaction. `CommitPoint`
  describes the marks that persistent bytes allow; choosing among them is a
  WAL-index matter. The read-mark slots, `readLock == 0` (ignore the WAL), the
  `minFrame`/`nBackfill` skip of frames already in the database, and
  `bShmUnreliable` read-only mode are not modelled.
* **WAL-index, locks, concurrency.** The `-shm` format, its header checksum,
  hash tables, locking protocol, memory barriers and the SEH paths are out of
  scope. So are resource errors during recovery (`SQLITE_NOMEM`, I/O errors).
* **Writer side.** Appending frames, `iReCksum` re-checksumming, WAL reset
  (new salts) and `journal_size_limit` truncation are not modelled. The
  scenarios only show their effects on the persistent bytes.
* **Big-endian checksums.** Every proof covers both byte orders, but the stock
  fixtures come from an x86-64 build and use little-endian words only
  (magic `0x377f0682`).
* **Database file.** The base pages are raw bytes. They are not tied to
  `Silmaril.Formats.Sqlite.File` (header parsing and the `readVersion = 2` WAL
  marker). That connection would be one small module importing both topics.

## Handoff: next slices

1. **Checkpoint.** State a backfill as a function from base image and log to
   database file (copy the last frame of each page up to a mark, then
   truncate or extend to `dbSize`), independently of `Snapshot.page?`. Under
   explicitly admitted quiescence (no writer, no reader on an older mark) and
   `Snapshot.Coherent`, prove that a complete checkpoint followed by a WAL
   reset gives a coherent empty-mark snapshot with the same image. The
   fixtures already pin the expected bytes. Not done in this slice.
2. **Writer and reset.** Model appending a transaction (encode frames with
   `frameSum` from `sumAfter lastCommit`) and prove that recovery then finds
   the new commit. Model a WAL reset under new salts, and prove that every
   older frame after the new prefix fails validation, as the `restart`
   fixture shows.
3. **WAL-index.** Take the `-shm` header and hash tables as a separate format
   whose recovery is `recover`, and relate `walFindFrame`'s hash lookup and
   `minFrame` to `latest`, given backfill correctness.
4. **Database glue.** Feed `Snapshot.image?` to `File.read?`, and connect
   `readVersion = 2` with the presence of a WAL.

## Checking

```
lake build --wfail +Silmaril.Formats.Sqlite.Wal.Thms \
  +Silmaril.Formats.Sqlite.Wal.Fixtures.Examples
```
