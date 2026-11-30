# Stock ATTACH session (SQLite 3.54.1)

The script below was run by the SQLite 3.54.1 command-line shell, built from
the vendored amalgamation (`corpus/sqlite/upstream/sqlite-amalgamation-3540100`,
hashes in `corpus/sqlite/upstream.sha256`) with

```
gcc -O1 -o sqlite3 shell.c sqlite3.c -lpthread -ldl -lm
./sqlite3 -version   # 3.54.1 2026-10-16 14:45:20 555e07ef…e6ca76 (64-bit)
```

in an empty directory, as `./sqlite3 main.db < fixture.sql`. It uses ordinary
SQL and the shell's `.system ls` only; no file bytes are edited. The database
files are not checked in: the Lean fixtures replay the session at the level of
`Attach.Conn` (`Defs.lean`, `Thms.lean`), and every theorem there names the
script line it reproduces. Two runs produced identical output and identical
files.

The script is a Markdown block rather than a `.sql` file so that it is not a
build input.

```sql
.bail off
.mode list
.separator |
PRAGMA journal_mode=DELETE;
CREATE TABLE t(k, v);
INSERT INTO t VALUES (1,'main-1'),(2,'main-2');
ATTACH 'aux1.db' AS aux;
CREATE TABLE aux.t(k, v);
INSERT INTO aux.t VALUES (1,'aux-1');
CREATE TABLE aux.u(k, x);
INSERT INTO aux.u VALUES (1,'u1'),(2,'u2'),(2,'u2b'),(NULL,'un');
ATTACH 'aux2.db' AS aux2;
CREATE TABLE aux2.u(k, x);
INSERT INTO aux2.u VALUES (2,'z');
ATTACH 'aux1.db' AS again;
SELECT '-- q1';
SELECT v FROM t;
SELECT '-- q3';
SELECT x FROM u;
SELECT '-- q4';
SELECT a.v, b.x FROM main.t AS a JOIN aux.u AS b ON a.k = b.k;
SELECT '-- q5';
SELECT a.v, b.x FROM MAIN.t AS a JOIN AUX2.u AS b ON a.k = b.k;
SELECT '-- q6';
SELECT a.v, b.x FROM aux.t AS a JOIN again.u AS b ON a.k = b.k;
ATTACH 'x.db' AS main;
ATTACH 'x.db' AS TEMP;
ATTACH 'x.db' AS Aux;
DETACH main;
DETACH temp;
DETACH nosuch;
SELECT '-- dbl';
SELECT seq, name, CASE WHEN file='' THEN '' ELSE replace(file, rtrim(file, replace(file, '/', '')), '') END FROM pragma_database_list;
CREATE TEMP TABLE t(k, v);
INSERT INTO temp.t VALUES (9,'temp-9');
SELECT '-- q2';
SELECT v FROM t;
DETACH temp;
SELECT '-- dbl2';
SELECT seq, name FROM pragma_database_list;
BEGIN;
SELECT count(*) FROM aux2.u;
DETACH aux2;
COMMIT;
DETACH aux2;
SELECT x FROM aux2.u;
SELECT '-- q7';
SELECT x FROM u;
SELECT '-- j1';
BEGIN;
INSERT INTO main.t VALUES (3,'main-3');
INSERT INTO aux.t VALUES (3,'aux-3');
.system ls
COMMIT;
SELECT '-- j2';
.system ls
ATTACH 'w.db' AS w;
PRAGMA w.journal_mode=WAL;
CREATE TABLE w.r(k);
INSERT INTO w.r VALUES (1);
SELECT '-- w1';
.system ls
```

## Native output

Standard output:

```
delete
-- q1
main-1
main-2
-- q3
u1
u2
u2b
un
-- q4
main-1|u1
main-2|u2
main-2|u2b
-- q5
main-2|z
-- q6
aux-1|u1
-- dbl
0|main|main.db
2|aux|aux1.db
3|aux2|aux2.db
4|again|aux1.db
-- q2
temp-9
-- dbl2
0|main
1|temp
2|aux
3|aux2
4|again
1
-- q7
u1
u2
u2b
un
-- j1
aux1.db
aux1.db-journal
aux2.db
main.db
main.db-journal
-- j2
aux1.db
aux2.db
main.db
wal
-- w1
aux1.db
aux2.db
main.db
w.db
w.db-shm
w.db-wal
-- after close
aux1.db
aux2.db
main.db
w.db
```

The last block (`-- after close`) is `ls` after the shell exited.

Standard error:

```
Error near line 26: database main is already in use
Error near line 27: database TEMP is already in use
Error near line 28: database Aux is already in use
Error near line 29: cannot detach database main
Error near line 30: no such database: temp
Error near line 31: no such database: nosuch
Error near line 38: cannot detach database temp
Error near line 43: database aux2 is locked
Parse error near line 46: no such table: aux2.u
```

## Files written

| File | SHA-256 |
|---|---|
| `main.db` | `d3ab863d695dedb0a05e23c50411bee046339532cbc01123850e675c67d58c0c` |
| `aux1.db` | `c7355a75a1e5207765dbba51c6dd3ec8e6bbec2f872f8b3147e5e7d014d5cf26` |
| `aux2.db` | `6a03010d4cb0840479b37bfd822629952e8f82152ffa89270e97150ad3806c88` |
| `w.db` | `e92c8f57396c5aeaee24bb87527797eec38b5b66f60d47aa8a5f1b827562c8b6` |

## What the transcript shows

* q1, q3: unqualified names search temp, main, then attached databases in
  attachment order; q2 after `CREATE TEMP TABLE t`: temp first.
* q4–q6: qualified equijoins, case-insensitive qualifiers, a `NULL` key that
  matches nothing, and one file (`aux1.db`) attached under two names as two
  slots (`aux` = 2, `again` = 4 in `PRAGMA database_list`).
* Errors at lines 26–31: `main`, `TEMP` and `Aux` are in use; `main` cannot be
  detached; `temp` is "no such database" while unopened (line 30) and
  "cannot detach" once opened (line 38); `aux2` is locked inside a read
  transaction (line 43).
* j1: during a two-database write transaction in `DELETE` mode both
  `main.db-journal` and `aux1.db-journal` exist; j2: after `COMMIT` both are
  gone. The super-journal (`main.db-mj…`) exists only inside `COMMIT` and is
  not visible here.
* w1: a WAL database has `w.db-wal` and `w.db-shm` while open; both are
  removed when the last connection closes.
