# Stock-SQLite WAL fixtures

Stock SQLite 3.54.1 wrote every file here, through ordinary SQL in its own
shell. No byte was edited. The shell is the vendored amalgamation
(`corpus/sqlite/upstream/sqlite-amalgamation-3540100`, hashes in
`corpus/sqlite/upstream.sha256`), built with no compile-time options:

```sh
gcc -O1 -o sqlite3 shell.c sqlite3.c -lm -lpthread -ldl   # x86-64 Linux
./sqlite3 --version
# 3.54.1 2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76 (64-bit)
```

Each scenario `<name>` has three files:

* `<name>.db` and `<name>.db-wal`: the database and WAL, copied with `.system cp`
  while the writing session still held them open. Closing the session would
  have checkpointed them.
* `<name>.checkpointed.db`: what stock SQLite wrote after it opened a copy of
  that pair, with no `-shm`, so it rebuilt the WAL index from the WAL alone,
  and ran `PRAGMA wal_checkpoint(TRUNCATE)`. This is the oracle for
  `Snapshot.image?` at the recovered last commit.

The salts are random, so a rerun produces different but equivalent bytes. The
files here are the pinned artifacts. The generator is kept as a Markdown code
block, not a `.sh` file, so it is not a build input. To regenerate, save it as
`generate.sh` outside the repository and run
`sh generate.sh <sqlite3> <output-dir>`.

```sh
# usage: generate.sh <sqlite3-binary> <output-dir>
set -eu
SQLITE=$1; OUT=$2
mkdir -p "$OUT"; cd "$OUT"
rm -f ./*.db ./*.db-wal ./*.db-shm
# Each scenario runs one stock shell session in WAL mode with automatic
# checkpoints off, and copies the database and WAL files with `.system cp`
# while the session still holds them open (closing would checkpoint).
run() { name=$1; shift; printf '%s\n' "$@" | "$SQLITE" -batch "$name.live.db" >/dev/null; }
PRE="PRAGMA page_size=512;
PRAGMA journal_mode=WAL;
PRAGMA wal_autocheckpoint=0;"
SNAP() { echo ".system cp $1.live.db $1.db && cp $1.live.db-wal $1.db-wal"; }
# commit: three committed transactions, no tail.
run commit "$PRE" \
  "CREATE TABLE t(id INTEGER PRIMARY KEY, x TEXT);" \
  "INSERT INTO t VALUES(1,'one'),(2,'two');" \
  "UPDATE t SET x='uno' WHERE id=1;" \
  "$(SNAP commit)"
# restart: a checkpoint, then a short transaction rewrites the WAL from its
# start under new salts; the older, longer frames behind it remain.
run restart "$PRE" \
  "CREATE TABLE t(id INTEGER PRIMARY KEY, x TEXT);" \
  "INSERT INTO t SELECT value, printf('%.100c', 'a') FROM generate_series(1,20);" \
  "UPDATE t SET x=printf('%.100c', 'b');" \
  "PRAGMA wal_checkpoint(RESTART);" \
  "INSERT INTO t VALUES(100,'new');" \
  "$(SNAP restart)"
# spill: a transaction larger than the page cache spills uncommitted frames
# to the WAL; the copy is taken before ROLLBACK.
run spill "$PRE" \
  "CREATE TABLE t(id INTEGER PRIMARY KEY, x TEXT);" \
  "INSERT INTO t VALUES(1,'kept');" \
  "PRAGMA cache_size=2;" \
  "BEGIN;" \
  "INSERT INTO t SELECT value+1, printf('%.200c', 'z') FROM generate_series(1,40);" \
  "$(SNAP spill)" \
  "ROLLBACK;"
# vacuum: VACUUM commits a smaller database size.
run vacuum "$PRE" \
  "CREATE TABLE t(id INTEGER PRIMARY KEY, x TEXT);" \
  "INSERT INTO t SELECT value, printf('%.200c', 'v') FROM generate_series(1,30);" \
  "PRAGMA wal_checkpoint(TRUNCATE);" \
  "DELETE FROM t WHERE id > 2;" \
  "VACUUM;" \
  "$(SNAP vacuum)"
rm -f ./*.live.db ./*.live.db-wal ./*.live.db-shm
# Oracle: stock recovery and checkpoint of a copy of each pair (no -shm is
# copied, so the reader rebuilds the WAL index from the WAL file alone).
for n in commit restart spill vacuum; do
  cp "$n.db" "$n.checkpointed.db"; cp "$n.db-wal" "$n.checkpointed.db-wal"
  printf '%s\n' "PRAGMA wal_checkpoint(TRUNCATE);" "PRAGMA integrity_check;" "SELECT count(*), total(length(x)) FROM t;" \
    | "$SQLITE" -batch "$n.checkpointed.db" | sed "s/^/$n: /"
  rm -f "$n.checkpointed.db-wal" "$n.checkpointed.db-shm"
done
sha256sum ./*.db ./*.db-wal | sed 's#\./##'
wc -c ./*.db ./*.db-wal | sed 's#\./##'
```

Output of the run that produced these files (checkpoint result, integrity check,
row count and total text length of the checkpointed copy):

```
commit: 0|0|0
commit: ok
commit: 2|6.0
restart: 0|0|0
restart: ok
restart: 21|2003.0
spill: 0|0|0
spill: ok
spill: 1|4.0
vacuum: 0|0|0
vacuum: ok
vacuum: 2|400.0
```

| File | Size | SHA-256 |
|------|-----:|---------|
| `commit.checkpointed.db` | 1024 | `6ad68b4a6f4f37c636643c5b06898fb78fa0255f96ba63dfd1516fdb2e30445c` |
| `commit.db` | 512 | `4c890efce5de01dde02a8b3e1dba51a9585cbc19a91ebedd040ea39deeda5fe7` |
| `restart.checkpointed.db` | 3584 | `a3e9e0569304c7f6bce3aa3b658382fb9c98c4bc02149b79080636aad4a9a3dc` |
| `restart.db` | 3584 | `6070d98c2ba12bac32ed7207b2ef7471ad8dfdbf687cb91da86765d7c7e1a25b` |
| `spill.checkpointed.db` | 1024 | `fa4c43828636c7e5d39edc6b6ad5ac0f64129266e98d0de4ffe97b324cab6efb` |
| `spill.db` | 512 | `4c890efce5de01dde02a8b3e1dba51a9585cbc19a91ebedd040ea39deeda5fe7` |
| `vacuum.checkpointed.db` | 1024 | `6ddd5908fcdbf23eb9073fcd2d9c31d2d39451637a1d639019cdb84ca132b484` |
| `vacuum.db` | 8704 | `6c3d6049986a5c2866fc1eb3d554fdd22d6d751ce73871843b7fe059a02ccefd` |
| `commit.db-wal` | 2176 | `2df4642e749b874d5e9dd009816bb00fb332adca6674c9707ac49f806c71b09c` |
| `restart.db-wal` | 7536 | `0eed315bb8bbd2740e299f3ec90267a1af40fd007d7cb05f252dd5301442c0d4` |
| `spill.db-wal` | 11288 | `ccb85c741958b3487c543c9821ba293091cd26718b98266b45d85d60b7d07395` |
| `vacuum.db-wal` | 3784 | `221a14ee6aa96f656853751e89e4c710c35d1d2938e6e6911c273797bdc9aef2` |
