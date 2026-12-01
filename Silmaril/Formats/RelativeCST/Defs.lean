module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.Span.KBytes.Defs
public import Silmaril.Formats.FileSpan.Defs

/-! # Relative concrete syntax trees

A `RCST Ann Val` is a typed tree in which internal nodes carry an annotation
and an absolute source span, while leaves are either:

- **supplied**: a caller-provided value together with its absolute span, or
- **ref**: a `Span.Relative` encoding the leaf's position relative to the
  root node's span (the value has been erased or not yet materialised).

## Shape-preserving operations

`RCST.erase root tree` replaces every `supplied` leaf with a `ref`, recording
the relative span. `RCST.reconstruct source root erased` replaces every `ref`
with a `supplied` by slicing a byte source. The annotation, span, and child
structure at every node are preserved by both operations.

## Coherence guarantee

After `erase root tree = some erased`, calling `reconstruct source root erased`
recovers byte values exactly when the source contains the right bytes at each
leaf's absolute span. See `Silmaril.Formats.RelativeCST.Thms`.

## Generic AST observation

`ASTObs` is a record of observation functions over a node type `N`, decoupled
from any concrete tree representation. Separates "what does the tree look like"
from the inductive representation.

## Efficient checked windows

`RCST.window source tree` slices the source byte array at a node's span after
checking `Fits`; it short-circuits without allocation on failure. -/

@[expose] public section

namespace Silmaril.Formats.RelativeCST

/-- A leaf: either a caller-supplied value with its absolute span, or an
unresolved reference expressed relative to the containing root span. -/
inductive CSLeaf (Val : Type*) where
  | supplied (abs : Span.Absolute) (value : Val)
  | ref      (rel : Span.Relative)
  deriving Repr

/-- A relative CST: internal nodes carry an annotation and an absolute span;
leaves are `CSLeaf`. -/
inductive RCST (Ann Val : Type*) where
  | leaf (l : CSLeaf Val)
  | node (ann : Ann) (span : Span.Absolute) (children : List (RCST Ann Val))
  deriving Repr

variable {Ann : Type*} {Val Val' : Type*}

namespace RCST

/-- The source span of a subtree: defined for nodes and supplied leaves, absent for refs. -/
def span? : RCST Ann Val → Option Span.Absolute
  | .leaf (.supplied abs _) => some abs
  | .leaf (.ref _)          => none
  | .node _ span _          => some span

/-- Shape-preserving map over leaves without changing structure or spans. -/
def mapLeaves (f : CSLeaf Val → CSLeaf Val') : RCST Ann Val → RCST Ann Val'
  | .leaf l        => .leaf (f l)
  | .node a s cs   => .node a s (cs.map (mapLeaves f))

/-- Erase concrete leaf values, encoding positions as `Span.Relative` from `root`.
Returns `none` when a supplied leaf does not lie within `root`. -/
mutual
  def erase (root : Span.Absolute) : RCST Ann Val → Option (RCST Ann Unit)
    | .leaf (.supplied abs _) =>
        (Span.Relative.erase root abs).map (fun rel => .leaf (.ref rel))
    | .leaf (.ref rel) => some (.leaf (.ref rel))
    | .node a span cs  =>
        eraseList root cs >>= fun cs' => some (.node a span cs')

  def eraseList (root : Span.Absolute) : List (RCST Ann Val) → Option (List (RCST Ann Unit))
    | []      => some []
    | c :: cs => do
        let c'  ← erase root c
        let cs' ← eraseList root cs
        return c' :: cs'
end

/-- Reconstruct leaf values by slicing `source` at each ref's absolute span.
Returns `none` when any ref does not fit within `source`. -/
mutual
  def reconstruct (source : KBytes) (root : Span.Absolute) :
      RCST Ann Unit → Option (RCST Ann KBytes)
    | .leaf (.ref rel) => do
        let abs   ← rel.reconstruct root
        let bytes ← source.sliceSpan? abs
        return .leaf (.supplied abs bytes)
    | .leaf (.supplied abs _) => do
        let bytes ← source.sliceSpan? abs
        return .leaf (.supplied abs bytes)
    | .node a span cs =>
        reconstructList source root cs >>= fun cs' => some (.node a span cs')

  def reconstructList (source : KBytes) (root : Span.Absolute) :
      List (RCST Ann Unit) → Option (List (RCST Ann KBytes))
    | []      => some []
    | c :: cs => do
        let c'  ← reconstruct source root c
        let cs' ← reconstructList source root cs
        return c' :: cs'
end

/-- Checked window: slice `source` at a node's span; returns `none` for leaves and
when the span does not fit the source. -/
def window (source : KBytes) : RCST Ann Val → Option KBytes
  | .node _ span _ => source.sliceSpan? span
  | _              => none

end RCST

/-- A generic AST observation record: functions that extract span and child-count
information from a node of type `N`, independent of the specific tree representation.
Callers supply implementations; the record provides a uniform interface. -/
structure ASTObs (N : Type*) where
  /-- The source span of a node, if recorded. -/
  nodeSpan   : N → Option Span.Absolute
  /-- The number of children, for internal nodes; `none` for leaves. -/
  childCount : N → Option Nat
  /-- Whether the node is a leaf (no children in the concrete syntax). -/
  isLeaf     : N → Bool

end Silmaril.Formats.RelativeCST
