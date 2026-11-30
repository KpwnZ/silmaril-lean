# SQLite rowid table b-trees: depth, page range and rowid order

This topic states when the pages reachable from a root page form a well-shaped
**rowid table b-tree**, for a restricted class of databases. It gives an
executable walker and proves the walker exact for that statement. It is a
structural slice. It changes no integrity verdict, and it makes no claim of
equivalence with `PRAGMA integrity_check`.

Pages are read only through existing contracts: table leaves (type 13) through
the landed leaf contract `LeafAt` (`Integrity.Layout`, with the reference decoder
of `Integrity.Decoder`), and table interior pages (type 5) through
`Interior.NodeAt` (the `Interior` topic). Nothing new is read from the bytes.

Reference: SQLite 3.54.1, the amalgamation vendored at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c` (SHA-256
`0c657666…ee52`; see the integrity topic README). Line numbers refer to that file.

## What is proved

- `walk?_eq_some_iff : walk? file header root = some tree ↔ TableTree file header root tree`.
  This gives soundness (`TableTree.of_walk?`), completeness within the class
  (`TableTree.walk?`), uniqueness (`TableTree.unique`) and `walk?_eq_none_iff`.
- `readPage?_eq_some_iff`: the page reader returns exactly the pages `PageAt`
  describes. `PageAt` is `LeafAt` or `Interior.NodeAt` at the page's number,
  with the table kind.
- `sqliteOrderOk_iff`: `sqliteOrder` transcribes `checkTreePage`'s rowid
  bookkeeping (`maxKey`, `keyCanBeEqual`, `*piMinKey`). On every realized tree
  it decides the declarative `BTree.Ordered`.
- `TableTree.rowids_lt`: the flattened rows (`BTree.rows`, in key order) have
  strictly increasing rowids across all leaves, so rowids are also unique.
  `TableTree.pages_length_le`: the tree has at most `pageCount` pages.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only. There is no `sorry`,
  `native_decide`, `unsafe` or `implemented_by`.

## The statement

`TableTree file header root tree` is a conjunction of independent predicates over
a `BTree` (leaves, and interior nodes with their subtrees):

| Field | Predicate | SQLite 3.54.1 |
|---|---|---|
| `scope` | `Scope`: `HeaderAt`, `GeometryValid`, change counter = version-valid-for, pages end by byte 2^30, rollback journal, `largestRoot = 0` and `incrementalVacuum = 0` | header gates as in `PhysicalSupported`; no `checkPtrmap` |
| `realized` | `BTree.At`: each node is `PageAt` its number, and `children.map number = node.children` (the left children, then the rightmost one) | `checkTreePage` recursion (83731, 83801) |
| `uniform` | `BTree.Uniform h` (every leaf at depth `h`) with `h + 1 ≤ 20` | "Child page depth differs" (83804); "btree depth exceeds 20" (`nAbove > BTCURSOR_MAX_DEPTH`, 83680; 72180) |
| `nodup` | `tree.pages.Nodup` | "2nd reference to page" (`checkRef`, 83454), within one tree |
| `range` | every page in `1..pageCount` | "invalid page number" (83450) |
| `pages` | `TablePage.Valid`: `Leaf.Layout`, no leaf freeblock, no leaf overflow; `Interior.Node.Bounded` | per-page `checkTreePage` checks (see `Integrity` and `Interior` READMEs) |
| `ordered` | `BTree.Ordered` | "Rowid %lld out of order" (83771) |

`nodup` over a finite tree means the reachable pages form a tree. There is no
cycle, no subtree shared by two parents, and no child edge repeated.

### Separator inclusivity and the trailing child (checked against the C code)

`checkTreePage(iPage, &minKey, maxKey)` walks a page from the right. An interior
page checks its **rightmost child first, against the bound it received**
(83731), so the trailing child inherits its parent's bound. It then sets
`keyCanBeEqual = 0` (83732). For each cell, from the last, it checks the cell's
rowid against `maxKey` (83771), which is the smallest key reported by everything
to its right (`*piMinKey`, 83813: the leftmost key checked there, or the
bound if that part is empty). The check is strict, since `keyCanBeEqual` is
0 for interior cells. It then checks the left child with the cell's rowid as
bound (83801). Inside each call `keyCanBeEqual` starts at 1, so only the first key
checked below a bound may equal it (83775). Each tree starts with
`maxKey = LARGEST_INT64` (84037).

`BTree.Ordered` states this without the traversal. Take the in-order sequence of
leaf rows and separators (`BTree.entries`: `p₀ s₀ p₁ s₁ … pₙ`), followed by the
initial bound as a separator. Each neighbouring pair must strictly increase,
except that a row may **equal** the separator that follows it (`Entry.Step`). So:

- every row in a cell's left subtree is **at most** the separator (inclusive);
- the separator is **strictly below** every key to its right, including those of
  the trailing child;
- separators are strictly below the separator or bound that follows them, even
  across an empty leaf.

`sqliteOrderOk_iff` proves the transcription and this statement agree. In the
stock fixture every one of the 83 separators equals the last rowid of its left
subtree, so the equality case occurs in practice (`Examples.lean`).

## The walker

`walk? file header root`:

1. decides `Scope`;
2. finds the height along the leftmost path (`leftHeight?`, at most 20 levels);
3. builds the tree at exactly that height (`build`): a leaf is accepted only at
   height 0 and an interior page only above it, so all leaves end at one depth.
   A page budget of `pageCount` bounds the pages read on any file, cyclic
   ones included;
4. checks `nodup`, `range` and the per-page conditions, and runs
   `sqliteOrderOk`. The `nodup` check is core's pairwise `List.Nodup`
   decision, quadratic in the number of pages; a sorted check would be
   linear. Fine for fixtures, not tuned for large files.

### Unsupported is not invalid

`walk? = none` means only that no tree in the class exists (`walk?_eq_none_iff`).
It is **not a corruption verdict**. It conflates files outside the class with
trees that break a rule here. Outside the class:

- index b-trees (types 2 and 10), `WITHOUT ROWID` tables;
- overflow pages (`payloadLength > maxLocal` on a leaf);
- leaf freeblocks (`Leaf.Layout` assumes none);
- auto-vacuum and incremental vacuum (pointer-map checks);
- WAL databases, stale in-header page counts, files reaching the lock-byte page.

### Where this is stricter or narrower than stock

- Leaves inherit the landed leaf contract's strictness: a malformed record
  header or an empty payload is rejected (`cellAt`, see the `Integrity`
  README), where `checkTreePage` checks only "Bad cell header size" (83764).
- Conversely, `TableTree` accepts non-root pages with no cells (an empty leaf,
  or an interior page with only a rightmost child). `checkTreePage` accepts
  them too, but SQLite's cursor treats a descent into them as corrupt
  (`moveToChild`, 78231), so reading rows through a cursor fails on them.
  "Well-shaped" here means the checks listed above, nothing more.
- A child pointer of 0 leaves no tree here. `checkTreePage` returns early for
  page 0 without a message (83669).
- `nodup` is per tree. Stock's `checkRef` bitmap spans all trees, the freelist
  and pointer-map pages. Cross-tree ownership is not covered.
- Interior pages get only `Interior.Node.Bounded`. That excludes their
  freeblock, coverage and fragmentation checks (see the `Interior` README).
- The row count (`nRow`, 83713) and the logical checks are not covered. `rows`
  is the input they would consume.

## Fixture

`data/three-level.db` was written by SQLite 3.54.1, built from the vendored
amalgamation, through ordinary SQL only (generator in `data/README.md`). Two runs
give identical bytes. It has 512-byte pages, no reserved bytes, a rollback
journal and no auto-vacuum. The data is benign: table `t(id INTEGER PRIMARY KEY,
v TEXT NOT NULL)` holds rows 1..250 with 150 ASCII digits each.

| File | Pages | SHA-256 | integrity_check | quick_check |
|---|---|---|---|---|
| `three-level.db` | 88 | `8fd640ebbc11850e68a9ef2b5d93c64e75ca339e136de7c1f608bf648d92dcc9` | ok | ok |

Table `t` (root page 2) has three levels. The root has one cell (separator 111)
and children 72 and 73. Those are interior pages with 36 and 46 cells, over 84
leaves (pages 3–71 and 74–88). Page 1 (`sqlite_schema`) is a single leaf.

`Examples.lean` checks the walker on it with `#guard`. It checks the preorder page
list, the root's children and separator, the height, the leaf count, the 250
flattened rowids, both order checks, the 83 equal separators, a subtree and the
schema tree, and three no-claim cases. The expected values were read from the
file by a separate script, not by `walk?`. These are evaluated checks, not kernel
proofs. By `walk?_eq_some_iff`, every tree they observe satisfies `TableTree`.

## Checking

```
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Tree.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Tree.Examples
scripts/check-layout.sh
# Regenerate the stock file: see data/README.md, then compare the hash.
```

## Dependencies

- `Interior` (`Interior.NodeAt`, `Interior.read?_eq_some_iff`, `Node.Bounded`).
- `Integrity.Layout` (`LeafAt`, `HeaderAt`, `pageView?`), `Integrity.Decoder`
  (`decodeLeaf?`, `decodeLeaf?_of_leafAt`) and `Integrity.Physical`
  (`Leaf.Layout`, `adjacentOk`).

No shared module is changed.
