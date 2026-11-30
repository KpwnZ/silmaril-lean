# Wade’s 549-state ZFC proof-search machine

`Silmaril.Computability.BusyBeaver.ZFC549.Defs` supplies the exact binary table
generated from Andrew J. Wade’s `zf2.nql` at commit
`5d676aec074a94f598959cb3b7733a8f7781762f` of Stefan O’Rear’s
`metamath-turing-machines` project. The project’s MIT notice is retained with
the fixture. The pinned input SHA-256 is
`2b5cdcc71809ccfd8077a2f21e5dd78d4e32bffabe77468f15f76b80dea797ee`.
The generated [literal table](../../data/busy-beaver/wade-zfc549/machine.tm)
has 549 lines and 40,002 bytes, with SHA-256
`7f00dd5803bbb329e2e3bac9b7a7bb1724fca7e7baf833a35d41f7040e2af0ff`.
The fork’s checked-in `sample_out/zf2.tm` is the older 748-state table.
[Wade’s pinned source](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql) ·
[Upstream MIT notice](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/LICENSE) ·
[Older sample](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/sample_out/zf2.tm)

K230 was considered first. Its `k230.tm` matches the pinned release’s
SHA-256 and its external Rocq theorem relates blank-tape halting to a finite
refutation of `StandardZFC`. The release specifies license scopes for
particular dependencies and leaves reuse terms for the K230 table
unspecified. This fixture uses Wade’s licensed project output. ZF192’s
published Lean theorem concerns a separate first-order ZF presentation.
[K230 provenance](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/provenance.json) ·
[K230 license scope](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/THIRD_PARTY.md) ·
[K230 endpoints](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/coq/tm/Correct230.v) ·
[ZF192 statement](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Statement.lean)

## Format and execution

Each LF-terminated line is a state label, `=`, and one
`write direction target` triple per read symbol, in read-symbol order from
zero. Fields are separated by single ASCII spaces. A write is a canonical
decimal natural, a direction is lowercase `l` or `r`, and a target is an
exact row label or `HALT`. The first row is the sole label ending in
`(entry)`. The parser checks dimensions, labels, and references and gives
each row its zero-based state index. The parser accepts arbitrary positive
dimensions, with no short-notation limit on state labels or symbol digits.
A build-time executable regression checks that rendering the parsed typed
table recovers the entire literal text, including the terminal write and
move.
[Upstream emitter and interpreter](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/framework.py#L815)

There are 549 working states and 1,098 cells. The sole terminal cell is row
277, read symbol 1, at label `main()[101100111100111]`. Its source action
`1 r HALT` writes 1, moves right, and enters the uncounted terminal label.
The source starts at `0(entry)` on a bi-infinite all-zero tape with head
coordinate zero. Each nonterminal instruction writes, moves one cell, then
enters its target.

`NamedTable.toMachine` uses the existing BB convention. It erases the
terminal cell’s write and move and counts its attempted transition as the
final step. `NamedTable.toPhysicalMachine` instead preserves every source
write and move, representing working states as `some q` and the terminal
state as `none`. For physical runs start explicitly in `some 0` and stop
on entry to `none`. Counting a later BB undefined attempt from `none`
would add one step. The two views share the working prefix, and the BB halt
attempt occupies the same time index as the source action into `HALT`.
`NamedTable.step_eq_filter_physical` checks the one-step correspondence
in the Lean kernel.
[BB semantics](busy-beaver.md)

## Reproduce and check

From a checkout of the pinned upstream revision, with Python 3.13 and
`pyparsing` 2.4.7, run the upstream compiler. The table is a build-time input
here, and Silmaril does not run the upstream compiler.

```sh
PYTHONHASHSEED=1 python3 -B nqlaconic.py --print-tm zf2.nql > /tmp/wade-zfc549.tm
sha256sum /tmp/wade-zfc549.tm
```

The regression checkpoints were extracted from the pinned Python
interpreter and cross-checked using a sparse tape driven by the emitted
table. They compare the source label, absolute head coordinate and nine
symbols centered on the head at successive points through 4,096 instructions.
A separate test feeds the source’s terminal cell directly to the physical
and BB views. These finite comparisons check startup and execution
conventions.

```sh
sha256sum data/busy-beaver/wade-zfc549/machine.tm
lake build --wfail +Silmaril.Computability.BusyBeaver.ZFC549.Examples
```

When changing the pinned fixture locally, rebuild the module that calls
`include_str` so that Lean reads the new bytes.

## What a Lean proof of the search would require

Wade’s source gives a written argument for the ZFC inconsistency equivalence.
It implements a compact variant of Tarski’s S2 predicate calculus, with
equality and membership, detachment and generalization. The set axioms
emitted by the executable `main` are Powerset, Union and the combined
Infinity–Collection–Separation schema. Derivations are searched by enumerating
natural-number encodings of commands. Formulas and candidate command lists use
Cantor pairing. The stack persists between candidates, with code 0 for
`v₀ = v₀` available for padding and underflow. The program exits on formula
code 1, `v₀ ∈ v₀`. The executable dispatch in `main` and `select` specifies
the command order, including cases where older prose comments describe a
different ordering. Wade argues that this theory and ZFC interpret one
another.
[Exact source, including executable main](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql)

A Lean bridge would define that exact calculus and falsity convention,
prove formula/command decoding and capture/freshness invariants, and prove
the persistent stack search sound and complete for finite refutations.
It would relate arbitrary source command runs to the exact table through
its register encoding, initialization, dispatch and terminal simulation.
Finally it would prove the theory transports needed to relate the search
to a chosen scoped ZFC derivability predicate. Silmaril’s set-theory syntax,
soundness and model theorems supply a target for that transport. The
Metamath text checker supplies an example of executable checker soundness.
Its existing set.mm common-fragment correspondence leaves the larger
predicate/equality transport as separate work.
[Scoped ZFC theorems](../../Silmaril/Logic/SetTheory/Thms.lean) ·
[Metamath checker](../../Silmaril/Logic/Metamath/Verify/Thms.lean) ·
[Common fragment](logic-arithmetic.md)

The Lean results here concern table identity and bounded execution. The
published ZFC inconsistency argument is external to these results.
