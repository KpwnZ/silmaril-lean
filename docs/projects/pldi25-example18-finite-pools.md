# Finite physical pools for PLDI 2025 Example 18

`FinitePools.literal_related` starts at the literal InitCall pair
with the singleton incoming root in slot zero. A finite list gives
one designated public place per peer. List index `j` describes
physical slot `j + 1`. The list may be empty. Each pair of peer
blocks is distinct. Each is disjoint from the referent, the allocated
local cell, and all allowed callee write blocks. An operational
permit supplies an allocated byte, a fixed-point one-byte write, and
the absence of protectors on the peer's block. Allocation freshness
gives the separation from the local cell.

[Finite-pool definitions and step interface](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Thms.lean)
[Literal entry and adequacy](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Init/Thms.lean)

## Selected steps and the unselected frame

`Frames` records the thread relation and both write permits at
each physical peer index. `peer_step` inverts an actual combined
runtime reduction. A store gives a pair of related overwrites of
the selected byte and retains both borrow maps and call sets. A
poison-discard step leaves the state unchanged and advances the
script to its next store or empty return. `prefix_main` inverts an
actual main entry step by the unique primitive successor and uses
the same two steps to preserve every peer frame. After entry,
`phase_step_effect` supplies the matched main reductions and their
footprint on every admissible peer, including callee writes, free,
and EndCall. It supplies one source match for the selected step
before quantifying over peer frames.

`match_step` lifts the selected source reductions at the actual
physical index, with zero or more consecutive selections of that
index. It preserves each unselected thread lookup and the actual
byte and borrow tree at each unselected peer. The witness includes
the resulting relation and the strict per-slot rank decrease when
the source stutters. A peer store replays the remaining main prefix
and preserves its Reserved endpoint, or updates the current phase
directly after entry. The source continuation grammar supplies the
Activation source-safety transport at handoff, including all live
peers. The proofs reuse the model's two-slot entry, phase, and
interference results.
[Two-slot entry and observations](pldi25-example18-interleaved-entry.md)

## Scheduler and three-slot check

`simulation` instantiates the existing pool scheduler interface.
Finite matching preserves the selection order via
`MatchesSchedule`. `scheduler_adequacy` proves target safety from
source pool safety, matches return observations at any selected
slot, and transfers fair divergence on the original pools. The
main return observes publication and call erasure. A peer return
observes the empty value. `match_fair_rounds` preserves active-slot
coverage through contiguous intervals of physical target rounds,
including intervals that cross entry handoff. Related returns
are synchronous, and an omitted source slot carries the same
rank obligation regardless of pool size.
[Fixed-pool scheduler interface](pldi25-example18-two-slot-adapter.md)

The checked concrete pools have roots at blocks 1, 2, and 3. The
caller starts at InitCall and the two running peers write 20 and 30
respectively at offset zero of blocks 2 and 3. Both actual runtimes
execute `[0, 1, 2, 0, 1, 2]` with both peers returning before local
allocation. A second check applies the finite matching theorem to
that target run and observes both source returns, given source
pool safety.
[Three-slot Lean check](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The theorem assumes related installed straight-line callees,
the source pool safety premise for adequacy, and the disjoint
one-byte peer scripts above. Its observations concern the concrete
no-fork semantics. Alias-aware entry and activation, Iris, and
contextual refinement are outside its scope.

## Frozen anchors

The archive SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
The caller is in
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,59–136`
under `coq_artifact/simuliris/theories`. The indexed selections are
in `simulation/language.v:506–521`, with fair rounds in
`simulation/fairness.v:202–207` and the adequacy proof in
`simulation/adequacy.v:42–75,112–155,216–235`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
