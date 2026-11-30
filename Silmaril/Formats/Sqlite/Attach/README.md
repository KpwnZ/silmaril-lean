# ATTACH, DETACH and schema-name resolution

An abstract model of one SQLite connection's database list (`db->aDb[]`):
`ATTACH`, `DETACH`, the reserved `main` and `temp` slots, qualified and
unqualified table lookup, and a restricted snapshot query. Companion topics:
[`../Locking`](../Locking/README.md) (Unix rollback locks as byte ranges) and
[`../Commit`](../Commit/README.md) (super-journal versus per-file crash
atomicity).

## Authority

* Source: the vendored amalgamation
  `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256
  `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`
  (matches `corpus/sqlite/upstream.sha256`), `SQLITE_SOURCE_ID` check-in
  `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
* Documentation: `sqlite-doc-3540100.zip` from `https://sqlite.org/2026/`,
  SHA-256 `e9f634ac28a4c7b48f5c389e4b08c039654ec1487512092b330ccfcfdc0816e0`;
  page `lang_attach.html`, SHA-256
  `a8e395ff7d8241eb06d65923a018661eccc160e45147a8078211f3c20ab21c03`.

| Model | Source |
|---|---|
| `isNamed` (case-insensitive; slot 0 also answers to `main`) | `sqlite3DbIsNamed`, 125905 |
| `attach`: limit check, then name check over every slot | `attachFunc`, 125944, checks at 126023–126035 |
| `limit` default 10 | `SQLITE_MAX_ATTACHED`, 14967 |
| `detach`: skip unopened, `i < 2`, transaction or backup | `detachFunc`, 126170–126210 |
| order kept after detach | `sqlite3CollapseDatabaseArray`, 127381 |
| `schemaIndex?`, `locateQualified` | `sqlite3FindTable` with `zDatabase`, 127126–127137 |
| `searchOrder`, `locateUnqualified` (temp, main, then attachment order) | `sqlite3FindTable` without `zDatabase`, 127155–127166; `lang_attach.html` "least recently attached" |
| `Value.sqlEq` | comparison of values with no affinity under `BINARY` |

## Proven (`Thms.lean`)

* `open_wf`, `attach_wf`, `detach_wf`: well-formedness (`Conn.WF`: distinct
  case-folded names, `main` only on slot 0, slots past temp opened, distinct
  handles below `nextHandle`) is invariant.
* `attach_slots`, `attach_handle_fresh`: `ATTACH` appends one slot with a
  fresh handle. Attaching the same file twice yields two handles (pagers) on
  one physical file.
* `attach_reserved`, `detach_main`, `detach_temp`: `main`/`temp` cannot be
  attached over or detached; `DETACH temp` is "no such database" until temp
  is opened.
* `detach_attach`: `DETACH` exactly undoes `ATTACH`.
* Physical identity: a named file carries the identity token its VFS reports
  (`Source.file path ident`), and `Slot.sameFile` compares that, not path
  strings or handles. `:memory:` and private temporary databases are never
  shared.
* Committed writes: `Conn.commit` writes through one slot and propagates to
  every slot on the same physical file. `commit_alias`, `commit_other`;
  `eval_commit`: a qualified join is unchanged by a committed write to a file
  neither of its slots is on. `commit` models a write that succeeded; it does
  not check for readers that would make SQLite return `SQLITE_BUSY`.
  Model-only fixtures (the write `addU` is not part of the native script):
  `commit_shared` shows a write through `aux` seen through `again` (same
  file), `commit_separate` applies `eval_commit`, and `replace_local` shows
  that `setSchema` does not propagate.
* Alias coherence is not an invariant: `attach` takes each slot's contents
  as given and `setSchema` changes one slot, so two slots with the same
  `ident` can hold different contents. No theorem claims otherwise.
* Slot replacement: `locateQualified_setSchema` and `eval_setSchema` cover
  abstract replacement of one slot's contents (an already-captured snapshot)
  only. They are not committed-write theorems.
* `schemaIndex?_attach`, `locateQualified_attach`, `eval_attach`: attaching
  leaves resolved names unchanged.
* Precedence: `locateUnqualified_temp`, `locateUnqualified_main`,
  `locateUnqualified_attach` (an `ATTACH` never changes an unqualified lookup
  that resolved).
* `mem_join`: the equijoin's rows are exactly the projected matching pairs;
  `NULL` keys match nothing (`sqlEq_null_left`/`_right`).
* `Fixtures/Thms.lean`: the model reproduces every row and error of the
  native session in [`Fixtures/README.md`](Fixtures/README.md), kernel-checked,
  including `temp_shadows`: a TEMP table does change an unqualified lookup, so
  unqualified names are not separated.

## Snapshot scope

`JoinQuery.eval` reads one `Conn` value: whatever contents each slot holds.
SQLite starts a read transaction on each database file separately, when the
statement first touches it, and locks are per file. The model asserts no
global instant, and no consistency between reads of different files under
concurrent writers.

## Not modelled

* How the VFS computes identity tokens (for example `unixFileId`) and their
  correctness: the token is an input.

* Shared-cache mode ("database is already attached", `SQLITE_CONSTRAINT` at
  126078), encoding mismatch (126084–126088), open failures, `KEY`, URI `vfs=`,
  `SQLITE_DBCONFIG_ENABLE_ATTACH_{CREATE,WRITE}` (126064–126069) and
  `sqlite3_deserialize`'s reopen path.
* `sqlite_schema`/`sqlite_temp_schema` aliases (127139–127179), views,
  indexes (`sqlite3FindIndex`), triggers moved by `detachTempTriggers`.
* The query: only `SELECT` of columns from an inner equijoin of two tables on
  one key pair, columns of no affinity under `BINARY`. No `WHERE`, ordering
  (results compare as lists, which here equal the native order), affinity,
  collations, or other value types.
* `ATTACH` receives the file's tables; the schema is not decoded from bytes.
  Writes are whole-schema replacements (`Conn.setSchema`).
