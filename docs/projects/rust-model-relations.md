# Trace relations for sequential Rust model fragments

## Nested mutable reborrows

[`BorrowRelation.nested_agreement`](../../Silmaril/Semantics/Rust/BorrowRelation/Thms.lean)
relates the merged [Stacked Borrows slice](https://github.com/hiloopai/silmaril-lean/pull/5644)
and [Tree Borrows slice](https://github.com/hiloopai/silmaril-lean/pull/5645). Start
with one allocated, initialized byte and the two models' root tags. The Stacked
Borrows integer represents the byte by its unsigned value. Each event writes
a byte or makes an unprotected mutable reborrow, always using the newest tag
(or the root before the first retag). Each reborrow makes its fresh tag
current. The theorem quantifies over every initial byte and every finite
sequence of these events, with arbitrary depth and interleaving. Both runs
succeed, their observations agree after aligning write acknowledgements and
the issued tag numbers, and their final payloads agree under the byte
embedding. Explicit reads are outside this theorem.

At the top of the stack a unique write removes nothing, and an unprotected
default mutable retag pushes a new tag. In the tree, all existing nodes lie
on the current path, so the implicit read on a retag is local and preserves
their permissions. A write through the current tag is local to every node
and leaves each node unique. Induction on the events uses these facts and
keeps the fresh counter aligned with the number of issued tree tags. The
proof uses the Tree Borrows permission list in a private import because the
current public theorems expose individual transitions. Public lemmas for
retags and writes along a live path would let the proof depend on the tree's
public step interface alone. [Stacked Borrows §§6.2–6.3, Figs. 3–4][stacked-pdf]
· [Tree Borrows §§2.1–2.3, Fig. 1 and §3.2][tree-pdf]

## A separating trace

[`sibling_retag_separates`](../../Silmaril/Semantics/Rust/BorrowRelation/Thms.lean)
uses the larger one-byte fragment where writes and mutable retags may name
any previously issued tag. Retag from the root twice, then write `13`
through the first child. The names are `0, 1, 2` in the stack and
`[], [1], [2]` in the tree. Stacked Borrows uses a write effect for the
second retag, removing the first child, so the final write finds no granting
item. Tree Borrows uses a foreign read on the first child's reservation,
which survives and activates on the subsequent write. The theorem checks
the same three events against both runners, including the two retag results
before the Stacked Borrows fault and the Tree Borrows write result.
[Stacked Borrows §§6.2–6.3, Figs. 3–4][stacked-pdf]
· [Tree Borrows Fig. 1 and §§3.2, 4.1][tree-pdf]

An extension with explicit reads needs Stacked Borrows' `AccessRead` from
Fig. 3, which disables unique items above the granting item. Tree Borrows
already models reads that preserve a foreign reservation or freeze a
foreign unique tag. For reads through older tags, a new trace premise or
a new state relation must account for those different effects.
[Stacked Borrows §6.2, Fig. 3][stacked-pdf] · [Tree Borrows §2.2, Fig. 1][tree-pdf]

## Where RustBelt can attach

The [RustBelt slice](https://github.com/hiloopai/silmaril-lean/pull/5646)
has a fixed ordinary-slot view and returns copies from reads through shared
handles. A next theorem could compare the returned values of a finite
sequence of typed ordinary shared loads. Use a single initialized ordinary
slot, a map from each compared handle to that slot and a live shared tag,
and a stable read-only region for the duration of the sequence. Restrict
the code to loads of a copyable scalar and the payload to unsigned byte
values, represented as `BitVec 32` by zero extension in RustBelt and as
`Int` in Stacked Borrows. A successful-load theorem could then relate the
read observations via that embedding. Tree Borrows has shared retags and
reads in its slice. A version starting with the root tag needs Stacked
Borrows to add ordinary shared retags with a `SharedRO` grant, plus the
read rule. The RustBelt preservation lemma supplies the stable
ordinary value on its side. [RustBelt §§4.3, 5.3][belt-pdf]
· [Stacked Borrows §§4, 6.2–6.3][stacked-pdf] · [Tree Borrows §2.2, Fig. 1][tree-pdf]

Connecting that theorem to the RustBelt paper would also require a
correspondence from the typed source fragment to `λRust` ordinary shared
loads and their observation projection. The paper justifies those loads
via its lifetime-indexed fractured borrow. Its `Cell` proof instead uses
a non-atomic persistent borrow, a thread token, and temporary full access
inside the library call. Turning the merged `Cell` slice's call results
into a theorem about paper executions would require a separate account of
those call bodies and premises. RustBelt's logical relation and adequacy
theorem concern semantic typing and safety of `λRust`; the proposed
load theorem concerns observable values on the specified code domain.
[RustBelt §§4.3, 5.3, 6.1, 7][belt-pdf]

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.Rust.BorrowRelation.Thms
scripts/check-layout.sh
lake env leanchecker Silmaril.Proofs.Semantics.Rust.BorrowRelation.Trace
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.Thms
```

The rule references are to the published versions. The SHA-256 values identify
the author-hosted PDFs used for review.

| Paper | SHA-256 |
| --- | --- |
| [Jung et al., Stacked Borrows, POPL 2020][stacked-doi] ([PDF][stacked-pdf]) | `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439` |
| [Villani et al., Tree Borrows, PLDI 2025][tree-doi] ([PDF][tree-pdf]) | `2b804f5cd0a7855d603e5b8e19627d601f29307976cee1a765f52d9610077d80` |
| [Jung et al., RustBelt, POPL 2018][belt-doi] ([PDF][belt-pdf]) | `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9` |

[stacked-doi]: https://doi.org/10.1145/3371109
[stacked-pdf]: https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf
[tree-doi]: https://doi.org/10.1145/3735592
[tree-pdf]: https://www.ralfj.de/research/papers/2025-pldi-tree-borrows.pdf
[belt-doi]: https://doi.org/10.1145/3158154
[belt-pdf]: https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf
