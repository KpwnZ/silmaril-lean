# Crash atomicity: super-journal versus per file

Abstract crash models of one write transaction over several database files.
A state is what is on disk after a crash; `recover` is what the next opener
reads. Steps between syncs are separate, so any interleaving of per-file
writes is covered.

## Authority

Vendored `sqlite3.c` 3.54.1 (hashes in [`../Attach/README.md`](../Attach/README.md))
and, from `sqlite-doc-3540100.zip`: `atomiccommit.html`
(`5a5be7b660217c9408c8a81eaf2faa2d08832ed3790f895a0a713916ad856ea1`),
`wal.html` (`f3467b530b883d4a00574fe1a898b3d121ed72764ae28cf66941080ac0badb9e`),
`tempfiles.html` (`b9c7f358075ecff93675207807188857377df0dc2b9052a46651de21acb84a79`)
and `lang_attach.html` (transactions across attached databases are atomic
unless main is `:memory:` or the journal mode is WAL).

| Model | Source |
|---|---|
| `JournalMode.superCandidate`, `nTrans`, `usesSuperJournal` | `vdbeCommit` 90404, `aMJNeeded` 90431, test at 90483 |
| `superJournalPath` | 90530, 90546 |
| `SuperStep` order: super-journal written and synced, children name it, databases written, super-journal deleted | 90560–90600, `CommitPhaseOne(pBt, zSuper)` 90616, delete 90630 |
| `RState.recover`: a journal naming a missing super-journal is not played back | `pager_playback` 61855–61863; `hasHotJournal` comment 64141–64147 |
| `Naming.stock` | `-journal` 63928, `-wal` 63942, `-shm` 45659 |

## Proven (`Thms.lean`)

* `super_atomic`: with a super-journal, every reachable crash state recovers
  all participants `old` or all `new`; `super_outside`: other files stay
  `old`.
* `file_atomic`, `wal_atomic`: without one (single rollback participant,
  `:memory:`/temporary main, `synchronous=OFF`, or WAL), each file recovers
  `old` or `new`; `file_mixed`, `wal_mixed`: some crash state recovers one
  file `new` and another `old`.
* `usesSuperJournal_unnamed`, `usesSuperJournal_wal`,
  `usesSuperJournal_single`: the cases with no super-journal.
* Sidecar roles: `recover_shm` (`-shm` is never read by recovery),
  `wal_needed` (losing `-wal` after commit, mid-checkpoint, leaves a torn
  database), `journal_needed` (losing a hot journal leaves a torn database).
* `stock_paths`: the names observed in the stock fixture
  ([`../Attach/Fixtures/README.md`](../Attach/Fixtures/README.md), j1/w1).

## Open

* Mixed transactions: a WAL, `MEMORY` or `OFF` participant in a super-journal
  commit commits in phase one, outside the super-journal; not modelled.
* `PERSIST` and `TRUNCATE` invalidate the journal instead of deleting it; one
  abstract commit step stands for all three.
* Sync and directory-sync semantics, sector size, `IOCAP_*`, torn writes
  inside the journal, checksums, journal headers, and the WAL salt/checksum
  chain are abstracted to atomic durable steps.
* One transaction only; no concurrent readers, checkpoints racing writers, or
  WAL restart with readers.
* Not connected to the byte-level WAL topic ([`../Wal`](../Wal/README.md)) or to
  [`../Integrity`](../Integrity/README.md); `Wal` decodes and replays real
  `-wal` files, while `WState` here abstracts a log to empty, uncommitted or
  committed.
