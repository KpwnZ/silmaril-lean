# PLDI 2025 Example 18 call exit

The optimized program is the target. After the calls to `f` and `g`, the
unoptimized source alone writes zero through the already activated mutable
tag. Cleanup frees the local pointer cell, publishes the external scalar, and
discharges the singleton logical protection. Both sides then evaluate
`EndCall c;; #[]`. The checked result is
`Example18.match_published_exit` and its selected-thread lift
`Example18.match_published_exit_in_pool`.
[Lean theorem header](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Thms.lean)

## Frozen sources

Paths and line numbers below are relative to
`coq_artifact/simuliris/theories/tree_borrows/`. The ZIP is pinned at SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,77–145`
  gives the programs, function-entry retag, paired activation, the unknown
  calls, the source-only store, and the cleanup at lines 126–136. The proof ends
  with a call to `log_rel_adequacy` for `ctx_ref` at lines 139–145.
- `expr_semantics.v:460–463,486–488` gives `LetPS` and `EndCallBS`.
  `lang.v:364–373` composes the memory expression step with the borrow step
  on the same event. The expression step returns poison and spawns no threads.
- `bor_semantics.v:448–500,547–553,839–878,970–977` specifies the initialized
  entry snapshot, the nonchildren-only accesses under the live call set, and
  removal of the call after those accesses. An initialized Active entry
  schedules a write. Other initialized entries schedule reads.
  `defs.v:25–49` supplies the initialization, activity and cousin constraints.
- `trees_equal/trees_equal_endcall_law_2.v:231–299` matches the protector
  accesses. `trees_equal/trees_equal_endcall_law.v:1160–1181` preserves the
  forward relation under call removal after those accesses.
- `logical_state.v:141–172,320–349,798–822` distinguishes the operational
  call set, logical call payload, private heaplet witnesses, pure state
  relation, and authoritative Iris interpretation. The membership implication
  from `call_set_interp` runs from a logical entry to a live call and an
  operational protector at the owned location.
- `step_laws/steps_opt.v:33–41,422–432` publishes the unique tag and deletes its
  logical protection entry, yielding an owned empty call payload. In
  `step_laws/steps_refl_endcall.v:25–95`, `sim_endcall_own` uses source-pool
  safety to obtain the exit, matches the target step, deletes the empty token
  from the authoritative map, and maintains the other interpretations.

## Checked obligation

`publish_singleton` takes related heaps and blocks with a singleton logical
call payload and a scalar relation at its location. It publishes the tag,
empties the payload, and reestablishes the public/private heap clauses. Any
private witness lost by this update was for that scalar. Cross-call tag
disjointness keeps the other calls' private witnesses available. The runtime
protector still participates in the next snapshot.

`match_published_exit` derives liveness from the interpreted empty token.
Source well-formedness supplies initialization at the writer and Active,
initialized ancestors. It rules out initialized cousins with live protectors.
Unique tags and the runtime retag
footprint give exactly one write at the scalar and an empty snapshot at every
other block and signed offset. The singleton plan covers the snapshot.
The forward relation transfers the scheduled access and its constraints to the
target. Any successful covering plan yields the same explicit entries,
including entries materialized at the skipped child. This is the sparse
singleton instance of the frozen fold, where empty visits have no effect.

The actual `HeadImpureS` instance combines literal `EndCallBS` with
`EndCallIS`, including its permission changes. The exit produces the pending
anonymous let of poison on each side, then `after_exit_step` gives the
empty-value continuation. The paired exit has one source reduction for every
target reduction at the site. Both heaps, freshness counters, common call set,
forward block relation, all public or private heap evidence, and the remaining
logical calls are accounted for by the successor relation. The pool lift
replaces the selected slot on each side and preserves every peer's relation.

This uses the forward relation from the asymmetric protected-write increment
and the activated sparse protector-end match. The local match and pool lift
use the finite no-fork interface. [#5959](https://github.com/hiloopai/silmaril-lean/pull/5959)
[#6023](https://github.com/hiloopai/silmaril-lean/pull/6023)
[#5911](https://github.com/hiloopai/silmaril-lean/pull/5911)

## Remaining path to contextual refinement

- The exact runtime premises at the site are `ActivatedRetag.active` and
  `ActivatedRetag.footprint`. The first gives the strong protector installed
  by the one-scalar mutable retag and Active permission at the published
  location. Well-formedness supplies initialization. The second confines
  every initialized operational entry for the call to that block, offset,
  and tag. An empty logical
  payload gives liveness. The operational footprint needs a separate history
  or ownership argument through retag, activation, the unknown calls, the
  source-only write, and local deallocation. The forward state relation and
  source well-formedness must hold at the site. The pool lemma takes the
  selected continuation's thread evidence.
- For the earlier source-only store, `step_laws/steps_prot.v:352–403` uses
  the source heaplet, unique Active tag and per-byte ensuring access to prove
  the explicit heap write and borrow update. It composes the new source tree
  with the preexisting forward relation. The Lean asymmetric write theorem
  supplies the local tree leaf. Lifting that store to the full state,
  establishing the composition, and showing that both written scalars can be
  published are obligations of the earlier prefix.
- The general `trees_equal_remove_call` still needs preservation for implicit
  reads and multiple ending tags at one byte. The ownership bridge still
  needs the Iris ghost deletion, public call IDs, taint, tag/location control,
  and well-formedness preservation from `steps_refl_endcall.v:46–95`. The
  pure payload and heaplet view cover the liveness, disjointness and
  public/private clauses used here.
- Complete the open-call simulation and its framing through unknown code, then
  connect the thread and shared-state evidence to Simuliris. Forks and the
  scheduler and divergence obligations belong to adequacy, beyond the
  finite no-fork pool lift. The frozen proof uses
  `simulation/closed_sim.v:open_to_closed_call`,
  `simulation/adequacy.v:slsls_adequacy`, and
  `tree_borrows/adequacy.v:log_rel_adequacy` to pass from the logical
  relation to `ctx_ref`.
