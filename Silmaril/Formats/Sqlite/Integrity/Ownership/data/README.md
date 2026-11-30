# Stock-SQLite fixtures for global page ownership

`owned.db` and `ptrmap.db` were written by the pinned SQLite 3.54.1 shell
through ordinary SQL only. No database bytes were edited, and no mutated or
adversarial file is used.

| File        | Bytes | Pages | Free | Auto-vacuum  | SHA-256 |
|-------------|-------|-------|------|--------------|---------|
| `owned.db`  | 33792 | 66    | 23   | none (0)     | `be23d9e83e05b8bb52bea6a5b65f2798da4cd59184ab7a0fb89824292086eada` |
| `ptrmap.db` | 16384 | 32    | 15   | incremental (2) | `3270dfd22c2c537149d91cc9551ba19821e4a0cc886bbbc15521031db69bb057` |

Natively, both files give `ok` for `PRAGMA integrity_check` and for
`PRAGMA quick_check`. The page size is 512 with no reserved bytes.

- `owned.db`: table `t(id INTEGER PRIMARY KEY, v TEXT)` with an index
  `tv ON t(v)` and table `u(id INTEGER PRIMARY KEY, w BLOB)`. Index keys of
  up to 174 bytes spill (`maxLocal = 102`) on leaf and interior index pages;
  `u` holds blobs of up to 1200 bytes, two of which need two-page chains.
  Deleting rows leaves a freelist of one trunk and 22 leaves.
- `ptrmap.db`: the same `t` and `tv` under `auto_vacuum=INCREMENTAL`, so
  page 2 is a pointer-map page. No `incremental_vacuum` runs, so deleted rows
  leave a freelist of one trunk and 14 leaves.

## Pinned shell

The shell is `corpus/elf/sqlite/x86_64/sqlite3` (SHA-256
`26c71865aa7f7ce686f47e8b3c306b98b3d7fb3b181a759f388bb01284c1b870`), built
from the amalgamation pinned in `corpus/sqlite/upstream.sha256` (`sqlite3.c`
SHA-256 `0c657666…ee52`) and linked against `libsqlite3.so` in the same
directory (SHA-256
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`). The
generator copies that library to `libsqlite3.so.0` in a scratch directory and
sets `LD_LIBRARY_PATH` to it, so the system library is not picked up. Then
`sqlite_source_id()` reports
`2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.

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
rm -f "$out/owned.db" "$out/ptrmap.db"
run "$out/owned.db" <<SQL
PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT);
CREATE INDEX tv ON t(v);
CREATE TABLE u(id INTEGER PRIMARY KEY, w BLOB);
BEGIN;
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<40)
INSERT INTO t SELECT i, printf('%03d:', i) || substr(hex(zeroblob(200)), 1, 20 + 5 * i) FROM k;
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<12)
INSERT INTO u SELECT i, zeroblob(100 * i) FROM k;
COMMIT;
DELETE FROM u WHERE id % 3 = 0;
DELETE FROM t WHERE id > 30;
SQL
run "$out/ptrmap.db" <<SQL
PRAGMA page_size=512;
PRAGMA auto_vacuum=INCREMENTAL;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT);
CREATE INDEX tv ON t(v);
BEGIN;
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<30)
INSERT INTO t SELECT i, printf('%03d:', i) || substr(hex(zeroblob(200)), 1, 20 + 5 * i) FROM k;
COMMIT;
DELETE FROM t WHERE id > 20;
SQL
for f in owned.db ptrmap.db; do
  echo "$f $(wc -c < "$out/$f") $(sha256sum "$out/$f" | cut -d' ' -f1)"
  run "$out/$f" "PRAGMA integrity_check; PRAGMA quick_check; PRAGMA page_count; PRAGMA freelist_count; PRAGMA auto_vacuum;"
done
```

## Claim extractor

The claims recorded in `../Examples.lean` were produced by this script, which
shares no code with the Lean modules. It walks every b-tree from page 1 and
from each schema row's root page (breadth-first, each cell's left child in
cell order, then the right child), follows the overflow chain of every
spilled cell (checking its length against the payload split of
`btreePayloadToLocal`, line 73967), and reads the freelist trunks and their
leaves. Save it as `claims.py` outside the repository and run
`python3 -I claims.py <file.db>`.

```python
# usage: python3 -I claims.py <file.db>
import sys

data = open(sys.argv[1], "rb").read()
be = lambda off, n: int.from_bytes(data[off:off + n], "big")
P = be(16, 2); P = 65536 if P == 1 else P
U = P - data[20]
pages = be(28, 4)
page = lambda n: data[(n - 1) * P:n * P]

def varint(b, i):
    v = 0
    for k in range(8):
        v = (v << 7) | (b[i + k] & 0x7f)
        if b[i + k] < 0x80:
            return v, i + k + 1
    return (v << 8) | b[i + 8], i + 9

def local(p, kind):
    maxl = U - 35 if kind == 13 else (U - 12) * 64 // 255 - 23
    minl = (U - 12) * 32 // 255 - 23
    if p <= maxl:
        return p
    s = minl + (p - minl) % (U - 4)
    return s if s <= maxl else minl

def chain(first, payload, loc):
    out, n = [], first
    need = -(-(payload - loc) // (U - 4))
    while n:
        out.append(n); n = be((n - 1) * P, 4)
    assert len(out) == need, (first, len(out), need)
    return out

def tree(root, chains):
    pages_, todo = [], [root]
    while todo:
        n = todo.pop(0); pages_.append(n)
        b = page(n); h = 100 if n == 1 else 0
        kind = b[h]; cells = be((n - 1) * P + h + 3, 2)
        ptrs = h + (8 if kind in (10, 13) else 12)
        if kind in (2, 5):
            todo.append(be((n - 1) * P + h + 8, 4))
        for c in range(cells):
            off = be((n - 1) * P + ptrs + 2 * c, 2); i = off
            if kind in (2, 5):
                todo.insert(len(todo) - 1, be((n - 1) * P + off, 4)); i += 4
            if kind == 5:
                continue
            payload, i = varint(b, i)
            if kind == 13:
                _, i = varint(b, i)
            loc = local(payload, kind)
            if payload > loc:
                chains.append((n, chain(be((n - 1) * P + i + loc, 4), payload, loc)))
    return pages_

def schema_roots():
    roots, todo = [], [1]
    while todo:
        n = todo.pop(0); b = page(n); h = 100 if n == 1 else 0
        kind = b[h]; cells = be((n - 1) * P + h + 3, 2)
        if kind == 5:
            todo += [be((n - 1) * P + be((n - 1) * P + h + 12 + 2 * c, 2), 4) for c in range(cells)]
            todo.append(be((n - 1) * P + h + 8, 4)); continue
        for c in range(cells):
            off = be((n - 1) * P + h + 8 + 2 * c, 2)
            payload, i = varint(b, off); _, i = varint(b, i)
            assert payload <= U - 35
            hs, j = varint(b, i); types = []
            while j < i + hs:
                t, j = varint(b, j); types.append(t)
            j = i + hs; vals = []
            for t in types:
                if t == 0: vals.append(None)
                elif 1 <= t <= 4: vals.append(int.from_bytes(b[j:j + t], "big", signed=True)); j += t
                elif t >= 12: w = (t - 12) // 2; vals.append(b[j:j + w]); j += w
                else: raise ValueError(t)
            if vals[3]:
                roots.append(vals[3])
    return roots

chains = []
trees = [(r, tree(r, chains)) for r in [1] + schema_roots()]
trunks, leaves, n = [], [], be(32, 4)
while n:
    trunks.append(n); cnt = be((n - 1) * P + 4, 4)
    leaves += [be((n - 1) * P + 8 + 4 * k, 4) for k in range(cnt)]
    n = be((n - 1) * P, 4)
lean = lambda xs: "[" + ", ".join(map(str, xs)) + "]"
print("pageCount", pages, "pageSize", P, "usable", U, "largestRoot", be(52, 4))
print("trees :=", "[" + ", ".join(f"⟨{r}, {lean(ps[1:])}⟩" for r, ps in trees) + "]")
print("chains :=", "[" + ", ".join(f"⟨{o}, {lean(ps)}⟩" for o, ps in chains) + "]")
print("freelist := ⟨" + lean(trunks) + ", " + lean(leaves) + "⟩")
```
