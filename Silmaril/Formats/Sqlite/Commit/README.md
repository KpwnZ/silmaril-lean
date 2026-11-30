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

* `super_atomic`: every reachable crash state of the abstract `SuperStep`
  protocol recovers all participants `old` or all `new`. The protocol
  represents SQLite only when every participant is an on-disk file in
  `DELETE`, `PERSIST` or `TRUNCATE` mode with sync on (`Writer.superSupported`).
  That is a scope statement about the model, not a premise of the theorem. `super_outside`: other files stay `old`.
* `file_atomic`, `wal_atomic`: when each file commits on its own, each file
  recovers `old` or `new`. For rollback files this assumes ordered
  durability, with the journal synced before the database is written; nothing
  is claimed under `synchronous=OFF`. `file_mixed`, `wal_mixed`: some crash
  state recovers one file `new` and another `old`.
* Selection, kept separate from the protocol theorems:
  `usesSuperJournal_unnamed`, `usesSuperJournal_wal` and
  `usesSuperJournal_single` give the cases where `vdbeCommit` uses no
  super-journal. No theorem derives atomicity from `usesSuperJournal`.
* Sidecar roles: `recover_shm` (`-shm` is never read by recovery),
  `wal_needed` (losing `-wal` after commit, mid-checkpoint, leaves a torn
  database), `journal_needed` (losing a hot journal leaves a torn database).
* `stock_paths`: the names observed in the stock fixture
  ([`../Attach/Fixtures/README.md`](../Attach/Fixtures/README.md), j1/w1).

## Scope of recovery

Recovery is per file. Each opener plays back its own file's hot journal or
WAL. A rollback journal that names a super-journal is played back exactly
while that super-journal exists, and that existence is the only coupling
between files. Locks are per file too (`../Locking`).

## Open

* Unsupported: mixed-mode transactions, `synchronous=OFF`, and `:memory:` or
  temporary participants. Nothing is claimed about them.

* Mixed transactions: a WAL, `MEMORY` or `OFF` participant in a super-journal
  commit commits in phase one, outside the super-journal. This is not
  modelled and is unsupported.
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
