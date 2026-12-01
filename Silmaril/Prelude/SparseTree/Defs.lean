module

public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise
public import Init.Data.List.Basic
public import Init.Data.Option.Basic

@[expose] public section

namespace Silmaril.Prelude

universe u v

/-! ## SparseTree

A `SparseTree α h` is a complete binary tree of height `h` covering `2^h` leaf
positions (indices `0` through `2^h - 1`).  Each leaf holds an `Option α`.

The `vacant` constructor compresses a fully-absent subtree: rather than
materialising `2^h` explicit `none` leaves, one `vacant` node records that the
whole subtree is unoccupied.  Occupied subtrees use `node`. -/

/-- A sparse complete binary tree of height `h` with `Option α` leaves.
    - `leaf v`     – a single leaf (height 0) holding value `v`.
    - `vacant`     – a compressed all-absent subtree (height ≥ 1).
    - `node l r`   – two children, each of height one less. -/
inductive SparseTree (α : Type u) : Nat → Type u where
  | leaf   : Option α → SparseTree α 0
  | vacant : {h : Nat} → SparseTree α (h + 1)
  | node   : {h : Nat} → SparseTree α h → SparseTree α h → SparseTree α (h + 1)
deriving Repr

/-! ## Cell

The three-state result of looking up a position in a `Layout`. -/

/-- Three-state lookup result for a position in a `Layout`.
    - `pastEnd`   – position is at or past the logical extent.
    - `vacant`    – position is within extent but no value is stored.
    - `occupied v`– position is within extent and holds value `v`. -/
inductive Cell (α : Type u) where
  | pastEnd    : Cell α
  | vacant     : Cell α
  | occupied   : α → Cell α
deriving Repr, DecidableEq

/-! ## Layout

A `Layout α` pairs a `SparseTree` with an explicit logical extent.  Positions
`0 ..< extent` are within range (vacant or occupied); positions
`extent ..< 2^height` are past the end. -/

/-- A sparse tree with explicit logical extent.
    Invariant: `extent ≤ 2 ^ height`. -/
structure Layout (α : Type u) where
  height  : Nat
  extent  : Nat
  tree    : SparseTree α height
  hExtent : extent ≤ 2 ^ height
deriving Repr

/-! ## FilledLayout

A `FilledLayout α` extends a `Layout` with a named `default` value that fills
vacant positions, collapsing the three-state lookup to `Option`. -/

/-- A `Layout` with a named default that fills vacant in-range positions. -/
structure FilledLayout (α : Type u) extends Layout α where
  default : α

/-! ## SparseTree operations -/

namespace SparseTree

variable {α : Type u} {β : Type v}

/-- A tree where every leaf holds `none`.
    At height 0 this is an explicit `leaf none`; at height `h + 1` this is the
    compressed `vacant` constructor. -/
def allVacant (α : Type u) : (h : Nat) → SparseTree α h
  | 0     => .leaf none
  | _ + 1 => .vacant

/-- Look up the leaf at logical position `i` in a tree of height `h`.
    Returns `none` for vacant positions and for out-of-range positions (`i ≥ 2^h`). -/
def getLeaf : ∀ {h : Nat}, SparseTree α h → Nat → Option α
  | 0,     .leaf v,   0     => v
  | 0,     .leaf _,   _ + 1 => none
  | _ + 1, .vacant,   _     => none
  | h + 1, .node l r, i     =>
    if i < 2 ^ h then l.getLeaf i else r.getLeaf (i - 2 ^ h)

/-- Write value `v` to leaf position `i`, returning the modified tree.
    Has no effect when `i ≥ 2^h` (the index is at or beyond capacity). -/
def setLeaf : ∀ {h : Nat}, SparseTree α h → Nat → Option α → SparseTree α h
  | 0,     .leaf _,   0,     v => .leaf v
  | 0,     .leaf w,   _ + 1, _ => .leaf w     -- out of capacity: no-op
  | h + 1, .vacant,   i,     v =>
    if i < 2 ^ h
    then .node (setLeaf (allVacant α h) i v) (allVacant α h)
    else if i < 2 ^ (h + 1)
    then .node (allVacant α h) (setLeaf (allVacant α h) (i - 2 ^ h) v)
    else .vacant                               -- out of capacity: no-op
  | h + 1, .node l r, i,     v =>
    if i < 2 ^ h
    then .node (setLeaf l i v) r
    else if i < 2 ^ (h + 1)
    then .node l (setLeaf r (i - 2 ^ h) v)
    else .node l r                             -- out of capacity: no-op

/-- Map a function `f : α → β` over the `some` values in every leaf,
    preserving `none` leaves and `vacant` nodes. -/
def map (f : α → β) : ∀ {h : Nat}, SparseTree α h → SparseTree β h
  | _, .leaf v    => .leaf (v.map f)
  | _, .vacant    => .vacant
  | _, .node l r  => .node (l.map f) (r.map f)

/-- Occupancy tree: replace each occupied leaf value with `true`, keeping
    vacant leaves vacant.  The resulting `SparseTree Bool h` distinguishes
    occupied (`some true`) from vacant (`none`) at every position. -/
def occupancy : ∀ {h : Nat}, SparseTree α h → SparseTree Bool h
  | _, .leaf v    => .leaf (v.map (fun _ => true))
  | _, .vacant    => .vacant
  | _, .node l r  => .node l.occupancy r.occupancy

end SparseTree

/-! ## SparseTree.ofListAux

Recursively embed a list into a tree of a given height; the `none` entries
are determined by positions beyond the list's end. -/
namespace SparseTree

variable {α : Type u}

/-- Build a `SparseTree α h` from a lookup function `f : Nat → Option α`.
    Position `offset + i` maps to `f (offset + i)` in the leaves.
    No `vacant` compression is applied. -/
def ofFn (f : Nat → Option α) : (h : Nat) → Nat → SparseTree α h
  | 0,     offset => .leaf (f offset)
  | h + 1, offset =>
    .node (ofFn f h offset) (ofFn f h (offset + 2 ^ h))

/-- Build a `SparseTree α h` from `items`, reading `items[offset .. offset + 2^h - 1]`.
    Positions past the end of `items` become `none` leaves.
    No `vacant` compression is applied; use normalization passes if needed. -/
def ofListAux (items : List α) : (h : Nat) → Nat → SparseTree α h :=
  ofFn (fun i => items[i]?)

/-- Build a `SparseTree α h` from `items : List (Option α)`.
    `none` items create vacant leaves; `some v` items create occupied leaves.
    Positions past the end of `items` become vacant. -/
def ofOptionListAux (items : List (Option α)) : (h : Nat) → Nat → SparseTree α h :=
  ofFn (fun i => (items[i]?).join)

end SparseTree

/-! ## Height utilities

`minHeight n` is the ceiling of log₂(n): the minimum tree height sufficient
to index `n` positions. -/

/-- Minimum tree height sufficient for `n` positions: `⌈log₂ n⌉`.
    - `minHeight 0 = 0` (zero positions need no leaves)
    - `minHeight 1 = 0` (one position fits in a height-0 tree with 1 leaf)
    - `minHeight n = minHeight ⌈n/2⌉ + 1` for `n ≥ 2` -/
def minHeight (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else minHeight ((n + 1) / 2) + 1
termination_by n

/-- `n` positions fit in a tree of height `minHeight n`. -/
theorem minHeight_bound (n : Nat) : n ≤ 2 ^ minHeight n := by
  rw [minHeight.eq_1]
  by_cases h : n ≤ 1
  · simp [h]
  · simp only [h, ite_false]
    have hdiv  : (n + 1) / 2 < n             := by omega
    have ih    := minHeight_bound ((n + 1) / 2)
    have hceil : n ≤ 2 * ((n + 1) / 2)       := by omega
    rw [Nat.pow_succ]; omega
termination_by n

/-! ## Layout operations -/

namespace Layout

variable {α : Type u}

/-- Three-state lookup at position `i`. -/
def lookup (l : Layout α) (i : Nat) : Cell α :=
  if i < l.extent then
    match l.tree.getLeaf i with
    | none   => .vacant
    | some v => .occupied v
  else .pastEnd

/-- `Fin`-based accessor: always in bounds, so returns `Option α` directly
    (three states collapse to two: vacant returns `none`, occupied returns `some v`).
    Past-end is impossible by construction. -/
def get (l : Layout α) (i : Fin l.extent) : Option α :=
  l.tree.getLeaf i.val

/-- The list of occupied (non-none) positions within the extent. -/
def occupiedPositions (l : Layout α) : List Nat :=
  (List.range l.extent).filter (fun i =>
    match l.lookup i with
    | .occupied _ => true
    | _           => false)

/-- The occupancy layout: marks each occupied position with `true`,
    preserving extent, height and the past-end / vacant distinction. -/
def occupancyLayout (l : Layout α) : Layout Bool :=
  { height  := l.height
    extent  := l.extent
    tree    := l.tree.occupancy
    hExtent := l.hExtent }

/-- `IsOccupied l i`: position `i` is within the extent and holds a stored value. -/
def IsOccupied (l : Layout α) (i : Nat) : Prop :=
  ∃ v, l.lookup i = .occupied v

/-- Extract the tree's leaves for positions `0 ..< extent` as `Option` values. -/
def toOptionList (l : Layout α) : List (Option α) :=
  (List.range l.extent).map (fun i => l.tree.getLeaf i)

/-- Build a `Layout` from a list of values, all occupied.
    Uses logarithmic height (`minHeight n`) so the internal tree has
    `2^(minHeight n)` leaves, not `2^n`. -/
def ofList (items : List α) : Layout α :=
  let n := items.length
  { height  := minHeight n
    extent  := n
    tree    := SparseTree.ofListAux items (minHeight n) 0
    hExtent := minHeight_bound n }

/-- Build a `Layout` from a list of `Option` values.
    `none` entries create vacant positions; `some v` entries create occupied ones.
    Uses logarithmic height. -/
def ofOptionList (items : List (Option α)) : Layout α :=
  let n := items.length
  { height  := minHeight n
    extent  := n
    tree    := SparseTree.ofOptionListAux items (minHeight n) 0
    hExtent := minHeight_bound n }

end Layout

/-! ## FilledLayout operations -/

namespace FilledLayout

variable {α : Type u}

/-- Look up position `i`, using `default` for vacant in-range positions.
    Returns `none` only for past-end positions. -/
def lookup (fl : FilledLayout α) (i : Nat) : Option α :=
  match fl.toLayout.lookup i with
  | .pastEnd    => none
  | .vacant     => some fl.default
  | .occupied v => some v

/-- Extract the filled values for positions `0 ..< extent` as a plain list,
    substituting `default` at vacant positions. -/
def toList (fl : FilledLayout α) : List α :=
  (List.range fl.extent).map (fun i =>
    match fl.lookup i with
    | some v => v
    | none   => fl.default)   -- unreachable for in-range i, but needed for totality

/-- Build a `FilledLayout` from a list of values with a given `default`. -/
def ofList (items : List α) (default : α) : FilledLayout α :=
  { Layout.ofList items with default }

end FilledLayout

end Silmaril.Prelude
