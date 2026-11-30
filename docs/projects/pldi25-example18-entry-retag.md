# PLDI 2025 Example 18 entry retag

`Example18.Entry.start_entry_call` opens the same fresh call on both sides
and derives its live empty logical payload and absence of old operational
protectors. `retag_reserved_runtime` identifies the strong Reserved child
and exact initialized footprint of a successful literal sparse retag.
`retag_setup_reserved` matches the local copy, retag, pointer writeback and
let for an incoming referent with a singleton root. It supplies the Reserved
`FramedState` and exact runtime trees required by `Activation.Site`.
[Lean statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Thms.lean)
[Open-call proof](pldi25-example18-open-call.md)

## Frozen sources

Paths are relative to `coq_artifact/simuliris/theories/tree_borrows/`. The
frozen ZIP has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `examples/protected/mutable_reorder_write_up_activated_paper.v:9–20,39–44,59–96`
  opens the call, allocates and initializes the local pointer cell, copies
  its pointer, reborrows it, writes it back, and reaches the call to `f`.
  `examples/lib.v:7–21` expands `new_place` and `retag_place`.
- `expr_semantics.v:460–463,481–485,489–491,498–504,529–533` gives the
  expression rules and their literal results. `lang.v:364–373` composes
  heap and borrow effects on the same event.
- `tree.v:22–54,141–151` represents a node with its next sibling and
  first child. Inserting a child makes the former child forest the new
  child's sibling forest. `Source.Frozen.Tree.encode` visits the parent,
  sibling forest, and child forest in that order. For the singleton
  incoming root the resulting sparse list is root then child, with paths
  `[old]` and `[old, fresh]` respectively.
- `bor_semantics.v:780–809,890–898,918–926,934–946,965–969` gives the
  initial lazy Reserved permission, strong protector, insertion before
  the implicit read, numeric freshness, and call allocation. The read
  initializes the child at the one covered scalar.
- `step_laws/steps_local.v:71–101` proves the local copy with unchanged
  trees. `step_laws/steps_retag.v:305–318,328–365` matches reborrow creation
  and access and inserts the new tag's ensuring-access payload.

## Checked scope

Opening the call preserves the whole forward state relation. Existing
protector activity is unchanged because every old protector's call id is
below the old counter. Live ownership excludes an old entry for that id.
The proof inserts the empty token and preserves the bounds on previously
owned tags.

The sparse retag runs the existing positive-size borrow read on the newly
inserted child. On any successful run with the call fresh for the old
trees, the new child is initialized at the stated offset and lazy
elsewhere. The read preserves the other nodes' metadata, so the child is
the only initialized operational witness for that call across all blocks
and signed offsets.

The paired entry theorem starts with the already allocated and initialized
local pointer cell from `new_place`, the opened call, the related public
referent scalar, and the usual whole-state well-formedness and ownership
bounds. For a singleton referent root, the implicit read leaves the old
root entry unchanged. The theorem derives the paired trees and increments
the tag counter. It installs exactly the fresh tag and scalar in the
logical call payload, writes the fresh pointer into the separate local
cell on each side, preserves the public scalar and local allocation facts,
and proves both states well formed. The endpoints are the literal paired
`f` continuations accepted by the activation theorem.

For incoming referent trees with aliases, the runtime footprint theorem
applies to successful retags. Paired existence and preservation of the
state relation for such trees need a general implicit-read proof.
[Literal allocation and bounded composition](pldi25-example18-entry-allocation.md)
