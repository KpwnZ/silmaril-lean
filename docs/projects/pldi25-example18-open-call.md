# PLDI 2025 Example 18 open-call framing

`Example18.OpenCall.resume_f_then_g` composes the calls to `f` and `g` at their
frozen continuation sites. It yields positive single-slot runs to the pending
source-only store and target cleanup, the forward `StateRel`, source
well-formedness, and the exact source `ActivatedRetag` at the return from
`g`. The optimized expression is the target.
[Lean statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Thms.lean)

## Frozen sources

All paths are relative to `coq_artifact/simuliris/theories/`. The ZIP has
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,77–127`
  gives the continuation expressions. The proof retains the local pointer
  heaplets and call token across both `sim_call` uses (94–97, 112–114), changes
  the unique tag to Active with `sim_write_activate_protected` (99–110), then
  runs the source-only store (116–124). `examples/lib.v:7–21` and
  `notation.v:43` give the one-scalar pointer cell and the copy in the dereference.
- `tree_borrows/expr_semantics.v:84–86,460–472,498–504` gives argument
  substitution, the state-preserving `LetPS` and `CallPS`, and `WriteBS`.
  `tree_borrows/bor_semantics.v:918–927` gives `WriteIS` and
  `tree_borrows/lang.v:364–373` composes the heap and borrow steps.
- `tree_borrows/logical_state.v:141–172,320–349,421–449,579–591,798–828`
  gives public and private locations, full call-token ownership, the
  implication from logical entries to operational protection, and the
  authoritative tag, heaplet and state interpretations. The pure
  `Frame` retains the singleton logical entry and a separate runtime
  witness with the strong protector and its initialized footprint. An empty
  token can supply liveness at cleanup while its runtime protector still
  schedules an access.
- `tree_borrows/step_laws/steps_refl.v:287–293` supplies the related
  arguments and related returned results in `sim_call`.
  `simulation/closed_sim.v:629–693` derives source lookup from safety of the
  filled context and obtains the target body and its logical simulation
  from `prog_rel`, `progs_are` and `ext_rel`.

## Checked fragment

`resume_call` takes the two concrete table lookups and a `PublicRun` for
the substituted bodies. The certificate enumerates paired head reductions
under the respective evaluation contexts and relates their final results.
Allowed heads are pure calls and lets, and successful one-byte stores
to a common allocated location outside the caller's private heaplets and
protected scalar. The paired stores supply a scalar relation on the new
values and use `ProtectedWrite.write` on each side. The successful access
must leave the borrow tree literally unchanged on that side. The check
exercises a substituted body that changes a public byte from 1 to 7 at a
negative offset.

The proof derives the public relation at each changed byte, transports the
rest of the public/private heap evidence, and verifies source
well-formedness using the unchanged heap domain and borrow trees.
`PreservesCaller` records those domain and tree equations on both sides and
the exact retained heaplet values. Pure table dispatch begins each positive
run. The final anonymous let discards the related result and exposes the
caller expression. `continuation_in_pool` lifts such runs at one index in
fixed-length pools, carries peer evidence, and takes the selected pair's
continuation evidence.

The intervening activation premise in `resume_f_then_g` is the match for
the concrete writes of 0 on the target and 10 on the source. It converts the
Reserved frame to Active. From the resulting pre-`g` ownership,
`preserve_store_premises` transports `ProtectedScalar`, `LocalCleanup`,
and the target's retained zero to the store/publication seam. Reaching
the literal source store also takes the local `Copy` and `DerefPS`
reductions and the equality between the tag path's last component and the
numeric tag. [Store and cleanup proof](pldi25-example18-endcall.md)
[#6253](https://github.com/hiloopai/silmaril-lean/pull/6253)

## Scheduler premise

The call result is a finite run of one selected slot on each side with
no intervening peer steps or forks. General related callees still require
the ghost frame across each admissible target reduction or schedule from
`open_to_closed_call`, including changes to the interpreted call map,
tag permissions and private heaplets. To invoke `LocalSimulation.schedulerAdequacy`,
the closed evidence must supply source pool safety, the ranked local match
and progress obligations for every selected target step, and
`FramedFinish` for a source-only completion. Dynamic pools and the Iris
satisfiability extraction to `ctx_ref` remain separate obligations.
[Scheduler adequacy note](pldi25-scheduler-adequacy.md)
[#6249](https://github.com/hiloopai/silmaril-lean/pull/6249)
