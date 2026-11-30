# Stock-SQLite fixtures with spilled payloads

`overflow-table.db` and `overflow-index.db` were written by the pinned
SQLite 3.54.1 shell through ordinary SQL only. No database bytes were edited,
and no mutated or adversarial file is used. The values are prefixes of the
text `"1,2,3,…,1500"`, long enough to spill.

| File                 | Bytes  | Pages | SHA-256 |
|----------------------|--------|-------|---------|
| `overflow-table.db`  | 8704   | 17    | `106e6e5c6f4a190997582ade21f515026eaa7cdf7bbd4b7e45857e82ec09238f` |
| `overflow-index.db`  | 39424  | 77    | `c16ef5a4bfc649874d87e5d0da33c6ca8c1416de71ae61faf68b14adcaa9cd98` |

Natively, both files give `ok` for `PRAGMA integrity_check` and for
`PRAGMA quick_check`. `freelist_count` and `auto_vacuum` are 0, and the page
size is 512 with no reserved bytes.

- `overflow-table.db` has one table `t(id INTEGER PRIMARY KEY, v TEXT)` with
  seven rows. Their record payloads are 477, 478, 600, 985, 986, 3004 and 8
  bytes. Those lengths exercise the inline boundary (`maxLeaf = 477`), the
  `minLocal` fallback (478, 986), the surplus split (600; 985 with
  `surplus = maxLeaf`) and a five-page chain (3004).
- `overflow-index.db` has the same table with 24 rows,
  `v_i = printf('%02d:', i) || prefix(120 + 40 i)`, and an index
  `tv ON t(v)`. Every index key spills (`maxLocal = 102`). The index has
  three leaves and one interior page (type 2) whose two cells spill.

## Pinned shell

The shell is `corpus/elf/sqlite/x86_64/sqlite3` (SHA-256
`26c71865aa7f7ce686f47e8b3c306b98b3d7fb3b181a759f388bb01284c1b870`).
It is built from the amalgamation pinned in `corpus/sqlite/upstream.sha256`
(`sqlite3.c` SHA-256 `0c657666…ee52`) and linked against `libsqlite3.so` in
the same directory (SHA-256
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`). The
generator copies that library to `libsqlite3.so.0` in a scratch directory
and sets `LD_LIBRARY_PATH` to it, so the system library is not picked up.
`sqlite3 --version` then reports
`3.54.1 2026-10-16 14:45:20 555e07ef33f69a09…`.

## Generator

Save the block as `generate.sh` outside the repository and run
`sh generate.sh <repo>/corpus/elf/sqlite/x86_64 <empty-scratch-dir> <out-dir>`.
Then compare the printed hashes with the table above. Two runs into fresh
directories gave identical bytes.

```sh
# usage: generate.sh <corpus-dir> <scratch-dir> <out-dir>
set -eu
corpus=$1; scratch=$2; out=$3
cp "$corpus/libsqlite3.so" "$scratch/libsqlite3.so.0"
run() { LD_LIBRARY_PATH="$scratch" "$corpus/sqlite3" -init /dev/null -batch -bail "$@"; }
# s(n): the first n characters of "1,2,3,...,1500"
DIGITS="WITH RECURSIVE c(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM c WHERE i<1500) SELECT group_concat(i, ',') FROM c"
rm -f "$out/overflow-table.db" "$out/overflow-index.db"
run "$out/overflow-table.db" <<SQL
PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT);
CREATE TEMP TABLE s AS $DIGITS;
BEGIN;
INSERT INTO t SELECT 1, substr((SELECT * FROM s), 1, 473);
INSERT INTO t SELECT 2, substr((SELECT * FROM s), 1, 474);
INSERT INTO t SELECT 3, substr((SELECT * FROM s), 1, 596);
INSERT INTO t SELECT 4, substr((SELECT * FROM s), 1, 981);
INSERT INTO t SELECT 5, substr((SELECT * FROM s), 1, 982);
INSERT INTO t SELECT 6, substr((SELECT * FROM s), 1, 3000);
INSERT INTO t VALUES(7, 'small');
COMMIT;
SQL
run "$out/overflow-index.db" <<SQL
PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT);
CREATE INDEX tv ON t(v);
CREATE TEMP TABLE s AS $DIGITS;
BEGIN;
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<24)
INSERT INTO t SELECT i, printf('%02d:', i) || substr((SELECT * FROM s), 1, 120 + 40 * i) FROM k;
COMMIT;
SQL
for f in overflow-table.db overflow-index.db; do
  echo "== $f"
  run "$out/$f" "PRAGMA integrity_check; PRAGMA quick_check; PRAGMA page_count; PRAGMA page_size; PRAGMA freelist_count; PRAGMA auto_vacuum;"
  sha256sum "$out/$f"
done
```
