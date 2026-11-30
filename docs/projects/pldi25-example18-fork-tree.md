# Finite descendant forks in the Example 18 growing pool

`Fork.Family.Spin.Tree.literal_related` starts from literal aliased
`InitCall` with the existing straight-line caller, one certified store
loop, and a finite list of pending fork trees. Both the parent continuation
and the child can start a finite no-fork script or inherit a pending fork.
Each split checks block disjointness between the entire parent and child
footprints, including blocks reserved for either subplan.
`Plan.prefixed` admits finite one-byte reads, literal stores, and
`readTo` commands before any certified fork. A `readTo` command
copies a byte under a named let and substitutes it into the store
operand. Both places belong to the pending slot's current footprint.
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
and splits. `match_prefix` inverts an actual non-spawning selection
and steps the source at the same index. A copy uses the stable write
permit to derive a read that preserves the borrow tree. With `readTo`,
the two copied scalars come from the public byte relation and appear
in the residual named lets with their scalar relation. The binding
step substitutes each scalar into its store operand. That binding
scopes over the store expression, leaving the remaining prefix and
fork outside its scope. The ordinary store proof then overwrites the
destination and the following let discards the store result.

Only the finite matching view hides pending prefixes and forks. It
reflects the actual shared state after each prefix step, using the
same alias-aware frame transport as ordinary peer stores. Each step
keeps all unselected slot lookups and peer byte and borrow-tree frames.
At literal entry, the pending byte relation follows from `StateRel`
and the existing public-place policy. Each paired write preserves it,
as do caller and other peer steps by the existing frame lemmas. A
split inherits both write permits and public bytes from the selected
union footprint. The caller stays in its current
aliased phase and the loop stays at its original physical index.
Ordinary selections reuse the caller replay, loop steps and peer
framing from #6512. A caller selection preserves each peer byte and
borrow tree, and writes in another slot preserve the unselected
certificates.
[Literal-entry adapter](pldi25-example18-fork-spin-entry.md)

`consume_births` counts every outstanding birth in each remaining
tree, including both subplans and descendants without physical slots.
Prefix steps preserve the plan list and its count. Each actual birth
reaches the certified fork and decreases the count by exactly one.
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

The three-birth client starts with an old alias. Slot one forks,
then writes 31 to block four, reloads it, binds the result into the
store to block three, and forks again. Lean checks both physical
traces, the value 31 at block three in both heaps after the second
parent fork, and certificate exhaustion. In the fair client the first round
`[3, 1, 3] ++ replicate 12 0` grows the pool from four slots to five
and takes the caller to Reserved. Both the original parent and its
child are live at the next boundary. In the second round, slot four
forks between slot one's copy and its binding. The finite peers and
caller return, and the infinite suffix selects the
same loop slot on the seven-slot pool. Fair transfer uses the explicit
reachable physical source-safety premise.
[Checked client](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The certified grammar uses one-byte reads and stores before forks,
including one scoped use of a copied value. Store scripts are the
leaves. The finite initial plans bound the number of births, and the
caller uses the existing straight-line `f/g` model.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, see
`tree_borrows/expr_semantics.v:11–39,460–477,489–504` for substitution
and the let, call, fork, copy and store steps, and `simulation/language.v:506–521` for indexed
replacement and append. `simulation/closed_sim.v:41–54,235–248`
gives the stutter and positive-source cases and pairs the spawned
children. `simulation/fairness.v:127–162,202–207` gives activity and
start-of-round coverage. `simulation/fairness_adequacy.v:679–692`
gives fair transfer under source safety.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
