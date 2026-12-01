module

public import Silmaril.Formats.RelativeCST.Defs
public import Silmaril.Formats.AnnotatedTree.Defs

/-! # AnnotatedTree ↔ RCST adapter

This module bridges `NaryTree Ann Tok` from `Silmaril.Formats.AnnotatedTree`
with the `RCST Ann Val` relative-CST type.

## Typed seam

An `NaryTree` does not carry source-span information: tokens are abstract
values and nodes have no attached position. To build an `RCST`, callers must
supply:

- `tokSpan  : Tok → Span.Absolute` — the absolute span of each token leaf,
- `nodeSpan : NaryTree Ann Tok → Span.Absolute` — the span of each subtree.

These are packaged in `SpannedNaryTree` so the adapter takes a single argument.

## Roundtrip

`toNaryTree (ofSpannedNaryTree t) = t.tree` holds definitionally when every
supplied leaf in the result is a token leaf and all annotations are preserved.
See `ofSpannedNaryTree_toNaryTree` below.

## Follow-up

Integrating incremental span derivation (nodeSpan from child hulls) and proving
it agrees with `FileSpan.hull` is deferred until the JSON-lane parser (#6670)
exposes its span computation. -/

@[expose] public section

namespace Silmaril.Formats.RelativeCST.AnnotatedTreeAdapter

open Silmaril.Formats.AnnotatedTree
open Silmaril.Formats.RelativeCST

/-- Companion data pairing an `NaryTree` with per-node and per-token spans. -/
structure SpannedNaryTree (Ann Tok : Type*) where
  tree     : NaryTree Ann Tok
  tokSpan  : Tok → Span.Absolute
  nodeSpan : NaryTree Ann Tok → Span.Absolute

variable {Ann Tok : Type*}

/-- Convert a spanned N-ary tree into an `RCST`. Token leaves become `supplied`
leaves; internal nodes keep their annotation and gain the recorded span. -/
def ofSpannedNaryTree (t : SpannedNaryTree Ann Tok) : RCST Ann Tok :=
  go t.tree
where
  go : NaryTree Ann Tok → RCST Ann Tok
    | .token v   => .leaf (.supplied (t.tokSpan v) v)
    | .node a cs => .node a (t.nodeSpan (.node a cs)) (cs.map go)

/-- Strip the RCST back to an `NaryTree`, discarding span information.
Ref leaves (which carry no value) are mapped to `default`. -/
def toNaryTree [Inhabited Tok] : RCST Ann Tok → NaryTree Ann Tok
  | .leaf (.supplied _ v) => .token v
  | .leaf (.ref _)        => .token default
  | .node a _ cs          => .node a (cs.map toNaryTree)

/-- Converting a spanned tree and then stripping spans recovers the original tree. -/
theorem ofSpannedNaryTree_toNaryTree [Inhabited Tok] (t : SpannedNaryTree Ann Tok) :
    toNaryTree (ofSpannedNaryTree t) = t.tree := by
  simp only [ofSpannedNaryTree, toNaryTree]
  induction t.tree with
  | token v => rfl
  | node a cs ih =>
      simp only [ofSpannedNaryTree.go, toNaryTree, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x hx
      exact ih x hx

end Silmaril.Formats.RelativeCST.AnnotatedTreeAdapter
