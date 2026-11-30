# PLDI 2025 Example 18 aliased entry through activation

`Entry.Allocation.init_allocate_retag_with_aliases` executes the twelve
literal entry reductions on both sides. A fresh local block leaves the
incoming referent allocation intact. The checked retag replays each old
item after the new first child. `Entry.retag_replay_cousins` uses
well-formed ancestry and the fresh numeric tag to identify the replayed
items as cousins of the fresh child. The allocation theorem returns the
Reserved frame, both exact ordered replays from the incoming states, and
the actual `CousinAllocation` on each side.

`Entry.Scheduled.init_call_to_active_with_aliases` starts from the two
literal one-slot InitCall pools. It requires an existing source descendant
and identifies that same item in the ordered sparse update after
activation. The entry steps give the checked prefix in `Scheduled.Step`.
The admitted finite call to `f` returns related results and preserves
the caller frame, block trees, local heaplet domains and disjoint store
permissions. `preserve_alias_caller` transports cleanup and cousin shape
through those exact effects. Target well-formedness follows from the
unchanged target layout and heap domain and the activation runtime's
unchanged counters and non-increasing live call list.

Ordinary source `PoolSafe` is stated at the literal InitCall pool in
`Scheduled.Step`. The existing syntax-based handoff theorem transports
it to `Activation.Step` at the call to `f`, using the checked entry prefix
and inverse step coverage. The actual finite source call run carries that
safety to the post-`f` pool. The checked activation then reaches the call
to `g` on both sides. The result includes source safety there and all the
fields of `PhaseScheduler.Active`, including the public-write policy.
`AliasedActivationRun.active_phase` gives the existing phase relation at
the literal call to `g`.
[Lean statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Thms.lean)

## Frozen anchors

The pinned ZIP has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Paths below are relative to `coq_artifact/simuliris/theories/`.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–29,39–48,59–113`
  gives the literal order and the proof through `f`, the copied pointer and
  the two different activation stores.
- `tree_borrows/examples/lib.v:7–21` expands `new_place` and
  `retag_place`. `tree_borrows/tree.v:22–54,141–151` explains the
  child/sibling ordering used in the ordered replay.
- `simulation/gen_log_rel.v:29–34` uses a source-indexed program
  relation. `simulation/closed_sim.v:629–693` gives the filled-expression
  step and call lifting used for the related call. The Lean callee model
  admits substituted results, paired public stores on disjoint blocks,
  and administrative lets.
- `tree_borrows/step_laws/steps_unique.v:245–269,319–370` obtains
  the source write from source safety and lifts it across the related
  trees. The alias-aware store proof uses the same source-safety seam.
  [Frozen activation cases](pldi25-example18-alias-activation.md)

## Scope

The entry seam accepts the `RootWithAliases` class from the checked
retag replay. Each side has one structural root, with explicit lazy
Disabled or explicit Frozen entries in the old forest at the retagged
byte. Other bytes retain their well-formed permissions. The more
general cousin permissions handled by safe activation need a separate
entry proof when the implicit retag read changes an old item. A live
initialized Frozen cousin remains a possible retag input. If it persists
to the source activation store, source safety rules it out there.

The selected runs use related program tables, an installed source
`f`, related arguments, and the disjoint public-store policy. The proof
ends at the Active `g` dispatch. Its endpoint can use the existing
Active-phase rules for `g` and the suffix. A ranked observation theorem
from aliased InitCall still needs an alias-aware replacement for the
singleton Reserved phase and its universally matched activation steps.
