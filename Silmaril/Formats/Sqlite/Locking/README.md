# Rollback locking of the Unix VFS as byte ranges

SQLite's five rollback lock levels (`lockingv3.html`) are, in the `unix` VFS,
POSIX record locks on bytes of the database file itself, not a separate lock
file. This topic models the record locks behind each level and each upgrade,
and derives the level-compatibility table from byte-range conflicts.

## Authority

Vendored `sqlite3.c` 3.54.1 (see [`../Attach/README.md`](../Attach/README.md)
for hashes) and `lockingv3.html` from `sqlite-doc-3540100.zip`, SHA-256
`fa67031159fc0658b6e3fcfa4e446c140838c75cb813ff9fafd47fdae927936f`.

| Model | Source |
|---|---|
| `pendingByte` … `sharedSize` | 16890–16896 |
| `Level` | `NO_LOCK` … `EXCLUSIVE_LOCK`, 16828–16832 |
| `step` (inserted `PENDING`, temporary `PENDING_BYTE` read lock for `SHARED`) | `unixLock`, 42520; requests at 42627–42700 |
| `Step.unlockShared`, `unlockNone` | `posixUnlock`, 42778 |
| `lockBytePage` | `PENDING_BYTE_PAGE`, 72295 |
| `shmBase`, `shmDms`, `WalLock.slot` | 45256–45257, 1932, 67166–67171, `unixShmLock` 45938 |

## Proven (`Thms.lean`)

* `conflicts_iff`: for every pair of holds, record locks conflict exactly when
  the levels are incompatible in `lockingv3.html` (`compatible`).
* `reachable_compatible`, `reachable_one_writer`, `reachable_exclusive_alone`:
  every state reachable through `unixLock`/`posixUnlock` steps (each upgrade
  granted only when its requested bytes are free) keeps all pairs compatible.
* `shared_blocked_iff`: a new `SHARED` request is refused exactly when another
  connection is at `PENDING` or `EXCLUSIVE`.
* `held_in_lockBytePage`: every rollback lock is on the database file and
  inside `PENDING_BYTE_PAGE` for each page size 2⁹ … 2¹⁶.
* `shm_slots_distinct`, `shm_db_disjoint`: the eight `-shm` lock slots are
  distinct and never conflict with rollback locks.

## Not modelled

* The transient `PENDING_BYTE` read lock taken while acquiring `SHARED`.
  Each upgrade is one atomic step: the lock is checked as part of the request
  (`shared_blocked_iff`) but never held, so its brief window, in which it can
  make a concurrent `PENDING` request fail, is not modelled.
* One database file only. Locks are per file, and so is the hot-journal
  recovery they guard (a hot journal needs no `RESERVED` holder on *that*
  file). Nothing orders locks across attached files, and transactions over
  several files get no locking guarantee here.

* Connections in one process: POSIX locks are per process, and SQLite's
  `unixInodeInfo` sharing (`nShared`, the `SQLITE_BUSY` at 42684) is not
  modelled; each connection here is its own process.
* Non-POSIX lock styles (dot-file, flock, AFP), `SQLITE_ENABLE_SETLK_TIMEOUT`,
  `SQLITE_TESTCTRL_PENDING_BYTE` (the test hook that moves `PENDING_BYTE`), NFS
  unlock handling, and Windows locking.
* WAL-mode lock protocols: only the slot layout is stated; read marks,
  checkpoint and recovery locking are not.
* Pager-level use of locks (hot-journal detection needs no `RESERVED` holder);
  `Commit` abstracts that.
