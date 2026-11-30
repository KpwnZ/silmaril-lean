# PLDI 2025 Example 18 activation with aliases

`Activation.activate_after_f_with_aliases` checks four literal steps on
each side from the continuations after `f`. They copy the local pointer,
dereference it, write 0 on the target and 10 on the source, and discard
the write result to reach the call to `g`. The theorem derives the
writer's initialized Reserved entries from the Reserved frame and the
forward tree relation. It executes the sparse write on both sides and
derives the Active frame, whole state relation, source and target
well-formedness, protected scalar ownership and local cleanup facts.

The checked class has the root followed by its fresh protected child
and existing cousins of that child. At the written byte each cousin has
an explicit Disabled entry. The byte is lazy or its protector is
inactive. `Activation.aliased_write` computes the exact output tree:
only the fresh child's written entry changes. Old entries, paths,
protector identities and tree order are retained. The executable checks
run the entry retag and write at a signed offset with a live strong
protector on a lazy Disabled cousin. That cousin is retained, and the
new protected writer becomes Active.
[Lean statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Activation/Aliases/Thms.lean)
[Executable checks](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Activation/Aliases/Checks.lean)

## Frozen access and caller premises

Paths are relative to `coq_artifact/simuliris/theories/tree_borrows/`.
The ZIP has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `examples/protected/mutable_reorder_write_up_activated_paper.v:19–29,39–45,94–113`
  places the activation after `f` and before `g`. The proof copies the
  pointer and reduces the dereference on each side before applying
  `sim_write_activate_protected`.
- `bor_semantics.v:330–376,379–402,448–466` defines the foreign write.
  It preserves the old initialization status. The live-call test is
  the same for weak and strong protectors.
  `defs.v:18–49` requires Active entries to be initialized and
  excludes protector metadata on interior-mutable Reserved entries.
- `logical_state.v:323–349,385–449` specifies the caller world's
  ownership and call protection. For a Reserved writer the
  `Foreign Cousin` clause permits an initialized Frozen cousin.
  `item_protected_for` also allows Frozen at an initialized byte
  when the call and protector strength agree. Neither clause
  excludes the live protected Frozen case. For an Active writer,
  the unique-ownership clause restricts initialized cousins to
  Disabled and interior-mutable Reserved.
- `step_laws/steps_unique.v:245–269,319–370,583–600` obtains the
  source write from safety of the actual source pool at the write,
  derives the target write with `trees_equal_allows_more_access`,
  and preserves the relation through the write. A blocked cousin
  surviving retag is compatible with the cited Reserved-world
  clauses. Whether it still blocks the source is decided at the
  reachable write after `f`.

`Activation.foreign_write` checks the complete raw transition on the
Lean side. An inactive protector includes an absent protector.

| Foreign byte | Live protector | Inactive protector |
| --- | --- | --- |
| Lazy | Remains lazy and becomes Disabled | Remains lazy and becomes Disabled, except interior-mutable Reserved is unchanged |
| Initialized | Write fails, including Frozen and Disabled | Remains initialized and becomes Disabled, except interior-mutable Reserved is unchanged |

The executable Frozen regression keeps the initialized cousin through
the retag, observes failure with its old call live, and observes
successful disabling with that call absent from the live set. For a
Reserved frame after `f`, `Activation.source_after_f_blocked` proves
that the actual source copy and dereference leave the state unchanged,
then rules out every `Activation.Step` of the resulting literal store
of 10 if a live initialized foreign item is still present there.

The paired theorem covers cousins preserved literally. The raw table
also permits disabling a previously Frozen cousin when it is lazy or
its old protector is inactive. Extending the paired result to such
changes would need to transport the other aliases' world facts. One-slot
InitCall refinement still uses the singleton phase model, including its
Reserved handoff and suffix premises.
