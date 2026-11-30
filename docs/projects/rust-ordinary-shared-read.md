# Ordinary shared reads across three Rust models

`BorrowRelation.OrdinarySharedRead.agreement` compares the values returned by
RustBelt, POPL20 Stacked Borrows, and Tree Borrows for finite histories of
ordinary shared reads of one initialized byte. Each history is a list of
RustBelt handles that resolve to the same ordinary slot. The list may be empty,
repeat a handle, or alternate between distinct aliases. Each model returns its
initial state and one value per read in order. [Lean theorem][thms]

## State relation

- RustBelt reads a `Slot.ordinary` through `Operation.read`. `Operation.get`
  is the `Cell` operation and returns `expectedCell` on an ordinary slot.
  The ordinary-slot check is a typed shared-store operation. The dynamic
  permission checks belong to Stacked Borrows and Tree Borrows. RustBelt holds
  a 32-bit word, so `wordOfByte` embeds the byte through its unsigned natural
  value. `wordOfByte_toNat` proves that values in `0..255` survive the embedding
  unchanged. [RustBelt model][belt] · [RustBelt §§4.3, 5.3][belt-paper]
- The POPL20 stack is top-first. The selected numeric tag must match the top
  item, whose permission is `.sharedRO` or `.sharedRW`. The tail, protector
  fields, and fixed active call list are arbitrary. The granting index is zero,
  so the prefix checked for protected `Unique` items is empty. `stack_access`
  proves the model's `AccessRel` and `access1_eq_some_iff` supplies the exact
  successful `access1` result. `stackRead` returns the separate memory byte only
  after that check succeeds. [POPL20 model][stack] · [Stacked Borrows §6.2, Fig. 3][stack-paper]
- Tree Borrows starts from the state reached by the first `.shared` retag of
  the initial root for that byte. `tree_shared_exists` proves this retag issues
  `[1]` for every byte. The child is frozen and the root unique. A `.read [1]`
  is local to both nodes and preserves those permissions. [Tree Borrows model][tree] ·
  [Tree Borrows §§2.2–2.3, 3.2][tree-paper]

The guards concern the initial states and the handle lookups. The proof derives
success from those guards for every read, threads each successor, and uses
one common byte list for the three observation sequences. This is a
value-observation relation for these Lean APIs. The history begins after
setup. Stack tag creation, older-tag accesses, writes, `Cell` mutation, raw
pointers, lifetime rules, call transitions, and allocation transitions are
outside its scope. The guarantee covers this one-location Lean fragment.
[Relation definitions][defs] · [Trace proof][trace]

The Lean examples include the byte `255` read three times using two aliasing
handles, a successful `.sharedRW` read, and two model-level failures. A lone
`.disabled` stack item yields `none` and no byte observation. RustBelt `.get`
on the selected ordinary slot yields `.error (.expectedCell 0)`.
[Lean examples][tests]

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Tests
make check CHECK_TARGETS=+Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Tests
lake env leanchecker Silmaril.Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Trace
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Thms
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Tests
```

The earlier two-model theorem concerns mutable retags and writes through the
newest tag. Its separating trace still applies to that larger issued-tag
domain. [Two-model trace relation][pair]

[defs]: ../../Silmaril/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Defs.lean
[thms]: ../../Silmaril/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Thms.lean
[trace]: ../../Silmaril/Proofs/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Trace.lean
[tests]: ../../Silmaril/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Tests.lean
[belt]: ../../Silmaril/Semantics/Rust/RustBelt/Defs.lean
[stack]: ../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Thms.lean
[tree]: ../../Silmaril/Semantics/Rust/TreeBorrows/Defs.lean
[pair]: rust-model-relations.md
[belt-paper]: https://doi.org/10.1145/3158154
[stack-paper]: https://doi.org/10.1145/3371109
[tree-paper]: https://doi.org/10.1145/3735592
