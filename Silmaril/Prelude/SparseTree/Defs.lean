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

namespace SparseTree

variable {α : Type u} {β : Type u}

/-- A tree where every leaf holds `none`.
    At height 0 this is an explicit `leaf none`; at height `h + 1` this is the
    compressed `vacant` constructor. -/
def allVacant (α : Type u) : (h : Nat) → SparseTree α h
  | 0     => .leaf none
  | _ + 1 => .vacant

/-- Look up the leaf at logical position `i` in a tree of height `h`.
    Returns `none` for vacant positions; returns `none` by convention for
    out-of-range positions (`i ≥ 2^h`). -/
def getLeaf : ∀ {h : Nat}, SparseTree α h → Nat → Option α
  | 0,     .leaf v,    _  => v
  | _ + 1, .vacant,   _  => none
  | h + 1, .node l r, i  =>
    if i < 2 ^ h then l.getLeaf i else r.getLeaf (i - 2 ^ h)

/-- Write value `v` to leaf position `i`, returning the modified tree.
    Has no effect when `i ≥ 2^h`. -/
def setLeaf : ∀ {h : Nat}, SparseTree α h → Nat → Option α → SparseTree α h
  | 0,     _,         _, v => .leaf v
  | h + 1, .vacant,   i, v =>
    if i < 2 ^ h
    then .node (setLeaf (allVacant α h) i v) .vacant
    else .node .vacant (setLeaf (allVacant α h) (i - 2 ^ h) v)
  | h + 1, .node l r, i, v =>
    if i < 2 ^ h
    then .node (setLeaf l i v) r
    else .node l (setLeaf r (i - 2 ^ h) v)

/-- Map a function `f : α → β` over the `some` values in every leaf,
    preserving `none` leaves and `vacant` nodes.
    Maintains the invariant that `vacant` compresses all-none subtrees
    whenever `f` is total (which it always is here). -/
def map (f : α → β) : ∀ {h : Nat}, SparseTree α h → SparseTree β h
  | _, .leaf v    => .leaf (v.map f)
  | _, .vacant    => .vacant
  | _, .node l r  => .node (l.map f) (r.map f)

/-- Occupancy tree: replace each occupied leaf value with `true`, keeping
    vacant leaves vacant.  The resulting `SparseTree Bool h` distinguishes
    occupied (`some true`) from vacant (`none`) at every position. -/
def occupancy {h : Nat} (t : SparseTree α h) : SparseTree Bool h :=
  t.map (fun _ => true)

end SparseTree

/-! ## SparseTree.ofListAux

Recursively embed a list into a tree of a given height; the `none` entries
are determined by positions beyond the list's end. -/
namespace SparseTree

/-- Build a `SparseTree α h` from `items`, reading `items[offset .. offset + 2^h - 1]`.
    Positions past the end of `items` become `none` leaves.
    No `vacant` compression is applied; use normalization passes if needed. -/
def ofListAux (items : List α) : (h : Nat) → Nat → SparseTree α h
  | 0,     offset => .leaf (items.get? offset)
  | h + 1, offset =>
    .node (ofListAux items h offset) (ofListAux items h (offset + 2 ^ h))

end SparseTree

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

/-- Extract the tree's leaves for positions `0 ..< extent` as `Option` values. -/
def toOptionList (l : Layout α) : List (Option α) :=
  (List.range l.extent).map (fun i => l.tree.getLeaf i)

/-- `n ≤ 2^n` for all `n : Nat`. Used to form the extent bound for `ofList`. -/
private theorem self_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [Nat.pow_succ]
    omega

/-- Build a `Layout` from a list, with `extent = items.length` and
    `height = items.length` (so `2^height ≥ extent` trivially). -/
def ofList (items : List α) : Layout α :=
  let n := items.length
  { height  := n
    extent  := n
    tree    := SparseTree.ofListAux items n 0
    hExtent := self_le_two_pow n }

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

/-- Build a `FilledLayout` from a list with the given `default` value. -/
def ofList (items : List α) (default : α) : FilledLayout α :=
  { Layout.ofList items with default }

end FilledLayout

end Silmaril.Prelude
