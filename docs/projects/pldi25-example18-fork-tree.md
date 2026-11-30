# Finite descendant forks in the Example 18 growing pool

`Fork.Family.Spin.Tree.literal_related` starts from literal aliased
`InitCall` with the existing straight-line caller, one certified store
loop, and a finite list of pending fork trees. Both the parent continuation
and the child can start a finite no-fork script or inherit a pending fork.
Each split checks block disjointness between the entire parent and child
footprints, including blocks reserved for either subplan.
[Theorem statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Spin/Tree/Thms.lean)

## Birth, framing and rank

`match_birth` inverts an actual runtime selection at the certified
parent and takes a physical source fork at the same index. Both pools
append the child at the old pool length, with unchanged shared state
and unchanged lookups at every unselected old slot.
`child_certificate` checks the child's code and footprint at the
fresh slot. `parent_certificate` checks the same-index continuation
under the let that discards the fork's poison result. The selected fork
is consumed, and the other pending certificates retain their positions
and splits. `match_discard` inverts and matches the actual let step
on both pools, exposing the next paired fork at the same index without
changing state, footprints or birth count.

Only the finite matching view hides pending forks and their pending
poison discards. It exposes ordinary scripts at the parent and child
indices. The split inherits both write permits from the selected
union footprint. The caller stays in its current
aliased phase and the loop stays at its original physical index.
Ordinary selections reuse the caller replay, loop steps and peer
framing from #6512. A caller selection preserves each peer byte and
borrow tree, and writes in another slot preserve the unselected
certificates.
[Literal-entry adapter](pldi25-example18-fork-spin-entry.md)

`consume_births` counts every outstanding birth in each remaining
tree, including both subplans and descendants without physical slots.
Each actual birth decreases that count by exactly one.
`ranked_match_step` and `match_steps`
conserve pool length plus this count. Each birth and peer selection
takes one actual source selection. Only an unmatched caller selection
uses the existing strict physical rank decrease.

## Fairness and checked trace

`match_rounds` instantiates the existing ranked fair-round matcher
on the actual growing pools, with reachable physical source safety.
It matches source rounds to nonempty contiguous intervals of target
rounds and preserves the current policy and descendant budget at
matched boundaries. Each active source slot is active on the target
at the same index at those boundaries. A child born during a round
is owed a selection if it is still live at the start of a later round.
`adequacy` gives reachable target safety and matching return
observations on all physical slots.
[Existing fair-round argument](pldi25-example18-family-fair-rounds.md)

The three-birth client starts with an old alias. The actual selections
`[1, 1, 4, 1]` fork at slot one, discard poison there, fork at slot
four, and fork again at slot one. Lean checks both physical traces and
certificate exhaustion directly. In the fair client the first round
`[3, 1, 3] ++ replicate 12 0` grows the pool from four slots to five
and takes the caller to Reserved. Both the original parent and its
child are live at the next boundary. The second round selects both
pending branches and runs the stores and returns at the two fresh
slots. The caller returns and the infinite suffix selects the
same loop slot on the seven-slot pool. Fair transfer uses the explicit
reachable physical source-safety premise.
[Checked client](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The certified grammar exposes a parent's next fork immediately after
the poison discard. Ordinary scripts are leaves. The result is bounded
by the finite initial plans. Arbitrary intervening code before another
fork, unbounded spawning, read-enabled or nested `f/g` bodies, arbitrary
contexts, and contextual refinement are outside this result.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, see
`tree_borrows/expr_semantics.v:460–477,489–504` for the let, call,
fork and store steps, and `simulation/language.v:506–521` for indexed
replacement and append. `simulation/closed_sim.v:41–54,235–248`
gives the stutter and positive-source cases and pairs the spawned
children. `simulation/fairness.v:127–162,202–207` gives activity and
start-of-round coverage. `simulation/fairness_adequacy.v:679–692`
gives fair transfer under source safety.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
