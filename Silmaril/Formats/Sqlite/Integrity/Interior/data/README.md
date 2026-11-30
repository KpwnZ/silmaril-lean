# Stock-SQLite interior-page fixtures

`table-index.db`, `schema-interior.db` and `spilled-index.db` were written by
SQLite 3.54.1 (Fossil check-in `555e07ef33f69a09…`), built from the
amalgamation this repository vendors at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/` (hashes in
`corpus/sqlite/upstream.sha256`), through ordinary SQL only. No database byte
was edited. Each uses 512-byte pages, no reserved bytes, a rollback journal and
no auto-vacuum. The data is benign: integers, ASCII digits and table names.

The generator lives here as a Markdown code block rather than a script file so
that `make scope` does not treat it as a build input. Its hashes and the native
`PRAGMA integrity_check` and `PRAGMA quick_check` results are in the topic
README (`../README.md`, "Fixtures").

To regenerate, outside the repository:

```sh
U=<repo>/corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O1 -DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION -I"$U" \
  "$U/shell.c" "$U/sqlite3.c" -lm -o sqlite3
./sqlite3 -version   # 3.54.1 2026-10-16 14:45:20 555e07ef33f6…
# save the block below as generate.sh, then:
sh generate.sh ./sqlite3 <output-dir>
```

The last lines it prints are the SHA-256 hashes; compare them with the README.
Two runs, and runs at different times, give identical files (the shell writes
no timestamps into the database).

```sh
#!/bin/sh
# usage: generate.sh <sqlite3-3.54.1-shell> <output-dir>
set -eu
SQLITE=$1; OUT=$2
mkdir -p "$OUT"
build() {
  rm -f "$OUT/$1"
  { printf 'PRAGMA page_size=512;\nPRAGMA auto_vacuum=NONE;\nPRAGMA journal_mode=DELETE;\nBEGIN;\n'; cat; printf 'COMMIT;\n'; } \
    | "$SQLITE" -batch "$OUT/$1" > /dev/null
  printf '%s integrity_check=%s quick_check=%s page_count=%s\n' "$1" \
    "$("$SQLITE" -batch "$OUT/$1" 'PRAGMA integrity_check')" \
    "$("$SQLITE" -batch "$OUT/$1" 'PRAGMA quick_check')" \
    "$("$SQLITE" -batch "$OUT/$1" 'PRAGMA page_count')"
}
build table-index.db <<'SQL'
CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER NOT NULL);
CREATE INDEX tv ON t(v);
WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM n WHERE i<400)
  INSERT INTO t SELECT i,(i*7919)%1009 FROM n;
SQL
i=0; schema=''
while [ $i -lt 40 ]; do
  schema="${schema}CREATE TABLE object_with_a_long_descriptive_name_$i(a INTEGER);
"; i=$((i+1)); done
printf '%s' "$schema" | build schema-interior.db
build spilled-index.db <<'SQL'
CREATE TABLE s(id INTEGER PRIMARY KEY,k TEXT NOT NULL);
CREATE INDEX sk ON s(k);
WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM n WHERE i<60)
  INSERT INTO s SELECT i,printf('%0150d',i) FROM n;
SQL
cd "$OUT" && sha256sum table-index.db schema-interior.db spilled-index.db
```
