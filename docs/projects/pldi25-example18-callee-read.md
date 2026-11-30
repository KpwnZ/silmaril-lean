# PLDI 2025 Example 18 public callee load

`Callee.Read.blocks_read_of_fixed_write` derives a successful, unchanged
one-byte read from an existing public store certificate. A write that
leaves the sparse tree literally intact must keep every explicit entry
it visits. At a local item that permits only an initialized Active
entry. At a foreign item the write leaves Disabled or
interior-mutable Reserved with no live protector, with the initialization flag unchanged.
Each of these cases is stable under a read. The proof also derives the
numeric tag lookup and exact ordered replay.

`Callee.Read.callee_load_match` inverts each actual target step of a
callee's named load binding in `Activation.Step`. It computes the loaded
scalar on each side, derives their relation from the public heap clause,
and checks the source step. Equality follows when the scalar relation
is equality. The full physical states and caller world remain the same,
including the sparse trees, live protectors, cleanup and store policy.
The local rank decreases across the load and the ensuing result
binding. `callee_loaded_return_match` checks the substitution at the
actual target step and consumes the related load on the source.

`Entry.Scheduled.init_call_read_f` installs an actual reader at the
literal `f` call and starts in the combined runtime at the aliased
InitCall expression. It checks the twelve entry steps, dispatch,
one-byte copy, and substitution of the loaded value into the callee's
return expression. The enclosing caller let then consumes that return
and reaches the literal post-`f` continuation. The premise permits a
public place in a separate old allocation, and the proof carries its
store certificate through local allocation and retag. The checked
example uses an auxiliary byte containing 37 and retains an existing
cousin on the referent allocation.
[Access and world theorems](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Read/Thms.lean)
[Literal entry client](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Thms.lean)
[Executable checks](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Checks.lean)

## Referent and adequacy boundary

The frozen program passes supplied closure arguments to `f` and `g`,
while the fresh protected retag stays in the caller's local pointer
cell. At `f`, reading the referent through its incoming root performs
a foreign read on the protected Reserved child. That read changes the
child to conflicted Reserved. If nothing changes the protector or
permission afterward, the later local activation write fails while
that call is live. At `g` the child is Active, so the same foreign
read fails the initialized protector check. The referent is also
private at `g`, where the heaps may hold 0 and 10. The theorem uses
the independent public byte and derives its scalar relation.

The existing `Callee.Body` admits results, paired stores and anonymous
administrative lets. `Callee.Read.read_body_not_admitted` checks that the
named load binding is outside that grammar. Consequently the existing
`Callee.ProgramRel` cannot certify this installed reader at
related arguments.

The one-slot adapter admits the installed reader separately for the full
caller run. `Entry.Scheduled.Read.reader_ranked` certifies each of the four
reader reductions in `Scheduled.Step`. The rank counts dispatch, copy,
named binding and the caller's discard. Every target reduction consumes
one source reduction. The read of the separate public byte leaves both
physical states and the Reserved caller world intact.

After the discard, a closed syntax permits only the literal `g` dispatch and
its admitted substituted body. `tail_runs_iff` and `tail_safe_iff` give the
same schedules, states and reachable reducibility in the installed
`Scheduled.Step` runtime and the base `Activation.Step` runtime. The adapter
therefore transports source safety from literal InitCall to the post-`f`
activation handoff. `init_call_read_refines` then uses the aliased ranked
scheduler through activation, `g`, the late source store, publication and
call exit. Every target return matches a source return with the existing
post-exit observation.

The observation theorem is scoped to safety and returns of one no-fork slot
with one incoming structural root and retained descendants. It requires
related well-formed entry states, a fixed-write certificate for the
separate public read, admitted base `g` tables, disjoint permitted stores
and source safety at literal entry. Fair-divergence and contextual
refinement are outside this interface.
[Ranked adapter and observation theorem](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Adapter/Thms.lean)

## Readers at both call sites

The frozen caller uses the same dispatch rule for `f` and `g`. The
activation sequence takes its continuation as a parameter, so the
actual named reader can occupy the literal `g` call. At that point the
referent is Active and private, and the temporary holding the protected
pointer is still local. `active_reader_ranked` derives the two loaded
scalars from a certified one-byte place on a separate public allocation.
Each actual target step has a source match with a strictly smaller
remaining reader rank. Dispatch, copy, named substitution and discard
leave both sparse states equal to their respective inputs. This preserves
the activated permission and protector, the private pointer cell, and
the public heap.

`init_call_two_readers` checks the 24 selections from aliased InitCall
through both readers and the activation between them. Reachable source
safety supplies the actual source activation write and the existing sparse
write inversion determines the paired Active states. The reader
certificates replay through entry and activation. The continuation after
`g` has no dispatch, so its schedules and reducibility transfer to the
existing cleanup scheduler with empty tables. This yields target safety
and matches every target return with the related published state and
ended calls. The checked client uses public values 37 and 53 in distinct
allocations, and verifies the activated tag, live call, and private
pointer and referent at `g`.

This one-slot no-fork interface admits the two installed named
one-byte bodies. Each read retains its fixed-write certificate, public
view and block separation from the referent. Fair-divergence transfer,
mixed readers with arbitrary admitted bodies, and contextual or peer
refinement are outside this theorem. The earlier f-only theorem continues
to admit the existing finite g grammar.
[Active reader and two-call theorem](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Aliases/Read/Adapter/Thms.lean)

## Frozen anchors

Paths are relative to `coq_artifact/simuliris/theories/`. The ZIP has
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[Frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,94–136`
  places the public-input Reserved call before the unequal protected writes,
  and the Active call before the source's zero store and publication.
- `tree_borrows/bor_semantics.v:330–376,395–402,448–466,890–905`
  specifies the foreign-read conflicts, live-call protector test and
  `CopyIS`. `tree_borrows/expr_semantics.v:489–493` gives `CopyBS`.
- `tree_borrows/expr_semantics.v:86,460–472` supplies argument substitution,
  `LetPS` and `CallPS` for the named reader and its caller.
- `tree_borrows/logical_state.v:142–172` supplies the public heap scalar
  relation and the private Active exception.
- `tree_borrows/step_laws/steps_read_write_simple.v:87–151` matches a
  public copy using actual reads, shared heap domains and the permission
  relation. The checked fixed-write class derives those accesses by
  computing the sparse fixed point.
