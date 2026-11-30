# Stock-SQLite table b-tree fixture

`three-level.db` was written by SQLite 3.54.1 (Fossil check-in
`555e07ef33f69a09…`), built from the amalgamation this repository vendors at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/` (hashes in
`corpus/sqlite/upstream.sha256`), through ordinary SQL only. No database byte
was edited. It uses 512-byte pages, no reserved bytes, a rollback journal and
no auto-vacuum. The data is benign: integers and ASCII digits.

The generator lives here as a Markdown code block rather than a script file so
that `make scope` does not treat it as a build input. The hash and the native
`PRAGMA integrity_check` and `PRAGMA quick_check` results are in the topic
README (`../README.md`, "Fixture").

To regenerate, outside the repository:

```sh
U=<repo>/corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O1 -DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION -I"$U" \
  "$U/shell.c" "$U/sqlite3.c" -lm -o sqlite3
./sqlite3 -version   # 3.54.1 2026-10-16 14:45:20 555e07ef33f6…
# save the block below as generate.sh, then:
sh generate.sh ./sqlite3 <output-dir>
```

It prints the native verdicts and the page count, then the SHA-256 hash; compare
them with the README. Two runs give identical files (the shell writes no
timestamps into the database).

```sh
#!/bin/sh
# usage: generate.sh <sqlite3-3.54.1-shell> <output-dir>
set -eu
SQLITE=$1; OUT=$2
mkdir -p "$OUT"
rm -f "$OUT/three-level.db"
"$SQLITE" -batch "$OUT/three-level.db" > /dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;
BEGIN;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT NOT NULL);
WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM n WHERE i<250)
  INSERT INTO t SELECT i, printf('%0150d', i) FROM n;
COMMIT;
SQL
for pragma in integrity_check quick_check page_count; do
  printf '%s=%s\n' "$pragma" "$("$SQLITE" -batch "$OUT/three-level.db" "PRAGMA $pragma")"
done
cd "$OUT" && sha256sum three-level.db
```
