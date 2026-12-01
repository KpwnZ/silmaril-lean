module

/-! # Dual-indexed token sequences (`Silmaril.KDTokens`)

A token sequence that caches both the token count and total byte span at each
binary tree node.

**Width** is an *explicit* `Nat` field on every node — explicit metadata chosen
at insertion time.  There is no implicit relation between a token value and its
width; the caller supplies the width.

**Complexity.**  On a raw `KDTree` both indexed lookups run in O(height) steps
(one comparison per tree level).  For a *canonical* `KDTokens` the left-packing
`push` invariant (`Canonical`) ensures the shape is a left-perfect binary tree,
bounding height to ⌊log₂ n⌋ + 1 steps — O(log n).  This bound is **expected
but not formally proved or benchmarked** in this module; it follows from the
standard left-packed-push shape argument but is not a Lean theorem here.

**Zero-width tokens** are valid.  `getByByte?` skips them — no byte offset
falls strictly inside a zero-width span.

The list denotation is `toList`, a `List (τ × Nat)` of (value, width) pairs.
Every other operation is specified relative to it.

## Coordination interface (for concurrent tasks)

Stable provisional types and signatures for the byte-storage bridge (#6686) and
n-ary extent tasks.  Import `Defs` only; do not duplicate instances already
present in the byte-bridge module.

* `KDTree τ` — the binary tree with dual cached measures
* `KDTree.tokenCount` / `KDTree.byteSpan` — O(1) cached reads
* `KDTree.toList : KDTree τ → List (τ × Nat)` — in-order denotation
* `KDTree.getByToken?` / `KDTree.getByByte?` — O(height) lookups on raw trees
* `KDTokens τ` — canonical subtype; lookups are O(log n) for canonical trees
  (expected, not formally proved or benchmarked)
* `KDTokens.listGetByByte?` — the pure-list denotational spec for byte lookup

Packed-leaf / UInt8 bridging is owned by a separate task; import `Defs` only. -/

@[expose] public section
namespace Silmaril

universe u
variable {τ : Type u}

/-- A binary tree with one value-width pair per node, caching token count and
total byte span.  The in-order traversal is the logical token order.

Invariant (`WellCounted`): for every `node t b l val w r`,
  `t = l.tokenCount + 1 + r.tokenCount` and `b = l.byteSpan + w + r.byteSpan`.

The `width` field is **explicit metadata**: it is supplied by the caller and
stored verbatim.  There is no relation between `val : τ` and `width`; in
particular nothing in this module derives a width from the token value. -/
inductive KDTree (τ : Type u) where
  | empty
  /-- `tokens` = total token count; `bytes` = total byte span (sum of widths).
  `val` is the center value; `width` is its explicit byte width (caller-supplied,
  not derived from `val`). -/
  | node (tokens bytes : Nat) (left : KDTree τ) (val : τ) (width : Nat) (right : KDTree τ)
  deriving Inhabited

namespace KDTree

/-- Cached token count. -/
def tokenCount : KDTree τ → Nat
  | .empty => 0
  | .node t _ _ _ _ _ => t

/-- Cached total byte span: sum of all widths. -/
def byteSpan : KDTree τ → Nat
  | .empty => 0
  | .node _ b _ _ _ _ => b

/-- In-order list of (value, width) pairs: the denotation of the tree. -/
def toList : KDTree τ → List (τ × Nat)
  | .empty => []
  | .node _ _ l v w r => l.toList ++ [(v, w)] ++ r.toList

/-- The cached counts are correct.  Leaves of a canonical tree always satisfy
this; it is used in proofs as a weaker condition than `Canonical`. -/
def WellCounted : KDTree τ → Prop
  | .empty => True
  | .node t b l _ w r =>
    t = l.tokenCount + 1 + r.tokenCount ∧
    b = l.byteSpan + w + r.byteSpan ∧
    l.WellCounted ∧ r.WellCounted

/-- Insert a (value, width) pair at the right end, maintaining left-packing.
When `left.tokenCount = right.tokenCount` the tree is perfect and becomes the
new left child of a fresh node; otherwise insertion follows the right spine. -/
def push : KDTree τ → τ → Nat → KDTree τ
  | .empty, v, w => .node 1 w .empty v w .empty
  | .node t b l val wval r, v, w =>
    if l.tokenCount == r.tokenCount then
      .node (t + 1) (b + w) (.node t b l val wval r) v w .empty
    else
      .node (t + 1) (b + w) l val wval (r.push v w)

/-- Build from a list of (value, width) pairs, pushing from left to right. -/
def ofList (items : List (τ × Nat)) : KDTree τ :=
  items.foldl (fun t p => t.push p.1 p.2) .empty

/-- The tree is in left-canonical form: equal to `ofList` applied to its own
in-order list. -/
def Canonical (tree : KDTree τ) : Prop :=
  tree = ofList tree.toList

/-- Look up by token index (in-order traversal).  **O(height)** on a raw
`KDTree`.  For a canonical tree the height is ⌊log₂ n⌋ + 1 (expected, not
formally proved) so the lookup runs in O(log n) steps; use
`KDTokens.getByToken?` when the canonical bound matters. -/
def getByToken? : KDTree τ → Nat → Option (τ × Nat)
  | .empty, _ => none
  | .node _ _ l v w r, i =>
    if i < l.tokenCount then l.getByToken? i
    else if i == l.tokenCount then some (v, w)
    else r.getByToken? (i - l.tokenCount - 1)

/-- Look up by byte offset.  **O(height)** on a raw `KDTree`.  For a canonical
tree the height is ⌊log₂ n⌋ + 1 (expected, not formally proved) so the lookup
runs in O(log n) steps; use `KDTokens.getByByte?` when the canonical bound
matters.

Zero-width tokens are transparent: no byte offset falls strictly inside a
zero-width span (`0 < w ∧ offset < s+w` is false when `w = 0`), so a
zero-width center value passes control to the right subtree unchanged. -/
def getByByte? : KDTree τ → Nat → Option (τ × Nat)
  | .empty, _ => none
  | .node _ _ l v w r, offset =>
    if offset < l.byteSpan then l.getByByte? offset
    else if 0 < w ∧ offset < l.byteSpan + w then some (v, w)
    else r.getByByte? (offset - l.byteSpan - w)

end KDTree

/-- A canonical left-packed sequence of width-annotated tokens, caching both
the token count (`size`) and total byte span (`byteSpan`).

Each token carries an explicit byte width (`Nat`) that is independent of the
token value.  The `Canonical` invariant ensures the underlying `KDTree` is a
left-perfect binary tree, bounding height to ⌊log₂ n⌋ + 1 steps, so indexed
lookups run in O(log n) steps (expected, not formally proved or benchmarked). -/
structure KDTokens (τ : Type u) where
  val : KDTree τ
  property : val.Canonical

namespace KDTokens

/-- The (value, width) pair list: the denotation of the sequence. -/
def toList (ts : KDTokens τ) : List (τ × Nat) := ts.val.toList

/-- Cached number of tokens. -/
def size (ts : KDTokens τ) : Nat := ts.val.tokenCount

/-- Cached total byte span: sum of all widths. -/
def byteSpan (ts : KDTokens τ) : Nat := ts.val.byteSpan

/-- Look up by token index.  O(log n) for canonical sequences — the
left-packing `push` invariant bounds height to ⌊log₂ n⌋ + 1 (expected, not
formally proved or benchmarked in this module). -/
def getByToken? (ts : KDTokens τ) (i : Nat) : Option (τ × Nat) :=
  ts.val.getByToken? i

/-- Look up by byte offset.  O(log n) for canonical sequences — same height
bound as `getByToken?` (expected, not formally proved or benchmarked).
Zero-width tokens are transparent; see `KDTree.getByByte?`. -/
def getByByte? (ts : KDTokens τ) (offset : Nat) : Option (τ × Nat) :=
  ts.val.getByByte? offset

/-- The empty sequence. -/
def empty : KDTokens τ := ⟨.empty, rfl⟩

/-- The list-level byte-offset lookup: the pure denotational specification of
`getByByte?`.  Scans left-to-right, decrementing the offset by each token's
width.  Returns the first positive-width token whose remaining offset is
strictly less than its width.  Zero-width tokens are skipped. -/
def listGetByByte? : List (τ × Nat) → Nat → Option (τ × Nat)
  | [], _ => none
  | (v, w) :: rest, offset =>
    if 0 < w ∧ offset < w then some (v, w)
    else listGetByByte? rest (offset - w)

end KDTokens

end Silmaril
