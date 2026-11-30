# Interleaved InitCall prefix for PLDI 2025 Example 18

`Entry.Interleaved.literal_prefixes` checks the twelve main selections
from the literal `InitCall` on each side to the Reserved call to `f`.
It uses the singleton incoming `RootReferent`, state well-formedness,
related public byte, ownership bounds, and the model's related
straight-line callee tables and public-write conditions. Every step
records its actual entry head and evaluation context. The head
footprint is the incoming referent and the local pointer cell at the
block returned by allocation.
[Lean statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/Thms.lean)
[Scheduled entry](https://github.com/hiloopai/silmaril-lean/pull/6324)

## Reciprocal interference

The peer writes one already allocated public byte. Its block must
differ from the incoming referent and each allowed callee write block.
Its `StablePermit` requires a one-byte write with a fixed-point tree
update and a block free of protected nodes. The peer's allocated byte
and the original fresh-block bound force separation from the new
local cell. `fresh_overwrite` preserves the selector because the
overwrite leaves the heap domain unchanged, and the peer store
leaves the block map and fresh call and tag counters unchanged.

`transport` replays the certified prefix after that overwrite.
The local copy, initialization and retag read their original bytes
and trees. The resulting state is the original endpoint with the
peer byte overwritten. In the other direction `advance` compares
any actual combined-runtime main reduction to the certified successor
using `Scheduled.primitive_unique`. It preserves the peer byte and
exact peer tree. The unprotected-tree condition in `StablePermit`
keeps the peer write valid when `InitCall` changes the live call set.

`commute_store` gives the physical schedules `[0, 1]` and `[1, 0]`
from the same adjacent main/store pair, reaching identical threads
and shared state. `insert_store` admits the store at any cut, including
before `InitCall` or between reductions of allocation or retag.

## Reached adapter handoff

`literal_interleaving` checks the physical schedule
`[0, 1] ++ List.replicate 11 0` on both sides. The running peer writes
`2` over `1` after `InitCall` and before allocation. The endpoint
derives the adapter's `Policy` and `StablePools` at the Reserved
main with the peer's poison let still running. The new ownership
token names only the incoming referent, and the local heaplet names
the fresh cell, so neither makes the peer byte private.

`reserved_peer_grammar` checks the admitted source syntax of both
handoff slots. Given `PoolSafe Scheduled.Step` at the literal source
pool, `source_handoff_safe` derives `PoolSafe Activation.Step` at
this reached pool. The proof lifts an Activation suffix to the
combined runtime at the same selections and endpoints, uses the
original safety hypothesis to obtain a successor, and uses the
grammar to show that the successor is an Activation step. The
physical adapter then applies from the reached pair through the
post-`f` activation and later phases.
[Source safety transport](https://github.com/hiloopai/silmaril-lean/pull/6338)
[Physical adapter](pldi25-example18-two-slot-adapter.md)

For safety and return matching from the initial pools under all mixed
schedules, the next proof needs a relation retaining the paired
remaining prefixes and the remaining related peer script. It must
match each physical selection while deriving target readiness from
source safety. In particular it must cover a peer that binds or
returns before the main reaches Reserved. For fair-divergence
transfer from literal entry, the match must also cover each active
source slot across the round containing the handoff and connect the
remaining selections to the adapter's contiguous round alignment.
The scope here is singleton-root entry and a finite, no-fork peer
on a disjoint block. Alias-aware activation, arbitrary peers,
Iris, and contextual refinement are outside this result.

## Frozen artifact

The archive SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, the entry expressions and
proof are in
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,59–110`.
The allocation and retag macros are in `tree_borrows/examples/lib.v:7–21,36–65`.
The head rules are in `tree_borrows/expr_semantics.v:417–441,460–463,481–519,529–533`,
with borrow operations in `tree_borrows/bor_semantics.v:780–809,882–898,918–946,965–969`.
The physical schedule and fair-round definitions are in
`simulation/language.v:506–521` and `simulation/fairness.v:202–207`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
