# Driver bags for Lemon control

Start with the client contract, define the abstract bag, then verify a high-level driver
bag against it. A lowering proof or translation validator relates a concrete Lir bag to
that high-level behavior. The existing parser validation connects its canonical Lir
lifecycle to installed assembly. These are proof dependencies. Implementations refine
upward from assembly through Lir and high-level control to the abstract bag. Return
observations travel in that direction. A finite completion guarantee transfers from an
abstract entry to a represented implementation entry only with separate progress evidence.
[Lemon Lir and assembly validation](sqlite-lemon-validation.md)

## Contracts and the high-level driver

`Contract` states the public admission predicate and admissible typed returns, ordered
observations, and final logical states. `AbstractBag` supplies behavior for each
typed request over private state and a shared import world. Its behavior depends
on a supplied environment of import relations. For Lemon, the abstract behavior
can use the lifecycle and control relations in `Grammar`. The reduction, error,
discard, and other action contracts describe the local calls and their resources.
[Driver definitions](../../Silmaril/Machine/DriverBag/Defs.lean) ·
[Lemon lifecycle](../../Silmaril/Machine/Lemon/Grammar/Defs.lean) ·
[SQLite action contracts](sqlite-lemon-validation.md#sqlite-action-contracts)

`ProgramBag` binds an exported request and private state to a `Program` term.
The syntax has a return and a typed import call with a continuation indexed by
its reply. It reuses Track A's dependent request signatures. The RVSDG action
script composes a fixed sequence of imports. The driver needs a reply to choose
its next call or return early. The finite term makes that choice explicit and
lets `Program.Runs` concatenate effect batches and thread the actual world
between calls. Term continuations are Lean functions. A future lowering must
choose a representable fragment or validate particular Lir bodies.
[Track A signatures](../../Silmaril/Semantics/TrackA/Interaction/Defs.lean) ·
[RVSDG action scripts](../../Silmaril/SSA/RVSDG/ActionScript/Defs.lean)

`Program.Safe` requires each reached import's precondition and checks the
continuation for every result, effect batch and post-world allowed by that import.
`Program.Safe.sound` uses any provider satisfying the local contract. It proves
`Program.Total` and matches every actual return to a postcondition witness.
The relation between provider state and logical world is carried through each
reply. A total provider must guarantee finite normal completion at that entry.
A model with faults or divergence supplies this guarantee from its own semantics.
An error or stop indicated by a typed reply can be an ordinary completed call.
`Refines.trans` composes representations and `Contract.Correct.of_refines`
transfers correctness to a refining bag with the same typed results and ordered
observations. Both judgments apply at represented entries. Each deployment must
establish the entry representation for the callers it admits.
[Transfer theorems](../../Silmaril/Machine/DriverBag/Thms.lean)

The regression gives the abstract driver its own two-path relation. A check of
a positive token can stop immediately or pass its post-world to an EOF import,
which returns a typed value and emits the second event. The independent client
contract constrains the response, event order and final world. The negative provider
allows the early return and also allows a check reply whose EOF continuation
cannot progress. Lean proves that this provider admits a finite driver return
and fails `Program.Total`.
[Regression](../../Silmaril/Machine/DriverBag/Checks.lean)

## Handoff to Lir and assembly

`LirInterface` assigns typed requests to actual exports and encoded arguments.
The build supplies the memory representation and the interpretation of actual
ordered `Lir.Receipt` values, raw results and endpoint effects. For a particular
installation, `LirValidation` requires coverage of the export and a finite routed
run for each represented total driver call. Every routed return must match a
high-level return, including final-state representation and observation adequacy.
The binding and receipt proof should identify each logical import through its
actual target and preserve the arguments and replies used by control, in order.
`LirValidation.sound` transfers the client guarantee to `Lir.Bag.MethodContract`.
`MethodContract.onlyReturns` then gives normal completion in the underlying
deterministic Lir semantics.
[Driver correspondence](../../Silmaril/Machine/DriverBag/Lir/Defs.lean) ·
[Lir transfer theorem](../../Silmaril/Machine/DriverBag/Lir/Thms.lean) ·
[Lir bag theorems](../../Silmaril/Machine/CBackend/Lir/Bag/Thms.lean)

For SQLite, future work must instantiate the abstract driver against the
tokenizer protocol and parser lifecycle, define concrete high-level control
and establish its import preconditions and continuation invariants for the
SQLite profile. It must then prove the correspondence for an actual installed
Lir bag and reconcile that proof with the canonical parser Lir contract and
the per-build native linking evidence. Local action bodies eventually
discharge the action contracts with their own progress, observation, ownership
and framing proofs.
[Remaining parser-control integration](sqlite-lemon-validation.md#remaining-parser-control-integration)

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.DriverBag.Checks
make check CHECK_TARGETS=+Silmaril.Machine.DriverBag.Checks
```
