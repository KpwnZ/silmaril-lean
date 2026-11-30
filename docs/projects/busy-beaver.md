# Busy Beaver machine semantics

`Silmaril.Computability.BusyBeaver.Notation` reads the exchange format from §2 of
*Determination of the fifth Busy Beaver value*. Rows are ordered from `A` and
separated by `_`. Each row lists adjacent three-character cells in read-symbol
order from `0`. An instruction gives a write digit, `L` or `R`, and an uppercase
target letter. `Table.parse` preserves `---` and written instructions in the
AST. `Table.elaborate` checks rectangular dimensions and write-symbol bounds and
returns a machine indexed by finite state and symbol types. `Program.parse`
combines both stages. The format uses 1–26 states and 1–10 symbols and accepts
no whitespace. [Paper, §2](https://arxiv.org/html/2509.12337v2#S2)

The blank run starts in `A` at cell zero on an all-zero, bi-infinite tape.
A defined transition writes, moves one cell, and changes state. `---` and any
instruction with an out-of-range uppercase target both denote an undefined
transition. The latter keeps its write and move fields in the AST. Attempting
an undefined transition counts as one step and preserves the last state, head
position and tape. A missing first transition therefore gives a first-halt
count of one. The source uses the legacy target letter to indicate a known
halting entry. The parser treats it as a halt marker regardless of reachability.

`Machine.runFor` returns either the configuration reached after the supplied
fuel or the last configuration together with unused fuel. `Machine.runFrom`
reads the live configuration after an exact number of steps. The blank-start
`Machine.haltTime` maps a machine to its first halt step as a Mathlib `Part Nat`.
`Machine.mem_haltTime_iff` characterizes membership, and
`Machine.firstHaltFrom_unique` gives uniqueness from any starting configuration.
`Machine.haltWithin_realizes` states that the executable bounded runner returns
exactly the partial-map value when the bound reaches it. The corresponding
`From` functions support arbitrary configurations.

`Silmaril.Computability.BusyBeaver.Bridge.Thms` gives a deterministic CSLib
configuration graph. Its length-indexed paths agree with `runFrom` on live
vertices, and a path ends at the terminal vertex exactly at the first halt
step. The Mathlib TM0 translation preserves the tape at instruction boundaries.
Each successful transition takes two TM0 microsteps, and a first halt at step
`n + 1` corresponds to the first undefined TM0 attempt at `2 * n + 1`.

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.Examples
```

The examples check both halt spellings, the six-step BB(2) champion, the
paper's two champion table formats, a write followed by left and right moves,
and malformed input. [BB(2) shift champions](https://wiki.bbchallenge.org/wiki/BB(2)#Champions)

## Experimental BLC halting bridges

The leaf Lake target `BLCTuringExperiment` checks both directions in
`tests/calculi/blc_turing`. The forward theorem `exists_normalization_tm2`
uses the BLC certificate search to produce one code for Mathlib's TM2 machine
`PartrecToTM2.tr`. The code fixes the start label and its finite,
transition-closed support `codeSupp c Cont'.halt` for every input. Execution
halts exactly when `WordHalts` holds, including the requirements of exact
decoding and closedness. The input is the singleton list containing Mathlib's
encoding of the word. The check also proves computability of the actual TM2
main stack as a list of symbol codes.
[BLC certificate search](https://github.com/hiloopai/silmaril-lean/pull/6008) ·
[Mathlib TM2 simulation and support](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/TuringMachine/ToPartrec.lean)

For each pair of positive state and symbol counts, `compileTable_computable`
gives a computable map from the parent's finite tables to complete closed BLC
words. The proof represents the tape by two finite lists and checks that each
bounded run agrees with the parent's state and relative tape. Minimization
over those runs recovers `Machine.haltTime`. Applying the exact BLC compiler
gives `compileTable_exact` for blank-tape halting and `WordHalts`.
The equivalences concern termination. The reverse proof recovers the parent's
first-halt count in the intermediate partial function, and the BLC observation
records only whether normalization occurs.
[Exact BLC compiler](https://github.com/hiloopai/silmaril-lean/pull/6001)

```sh
lake build --wfail BLCTuringExperiment
```

## Exact time maximum

`Silmaril.Computability.BusyBeaver.Maximum.Thms` defines `timeMaximum states symbols`
over all typed tables `Machine (Fin states) (Fin symbols)`. Each slot can be
undefined or contain any write, move and target triple. The maximum uses the exact
partial `Machine.haltTime`. An undefined value contributes zero, and a zero state
or symbol count gives zero by convention. In positive dimensions the all-undefined
table halts in one attempt, so a halting machine always attains the maximum.
`haltTimes_finite`, `timeMaximum_le_iff`, and `timeMaximum_attained` give finiteness,
the upper-bound contract, and attainment respectively.

`BB` specializes `timeMaximum` to two symbols. Lean proves `BB 0 = 0`, `BB 1 = 1`,
and `BB 2 = 6`. The zero-state case is a convention, since the exchange format
requires at least one state. For one state, a defined first entry keeps the machine moving
in a fixed direction onto fresh blanks. For two states, `twoState_six_steps`
checks the six-step machine separately from `twoState_upper`. The upper-bound
proof checks all 6,561 tables in the Lean kernel. For each table it verifies a
halt by step six, a table with all entries defined, or a short segment that can
repeat indefinitely. The last case checks agreement on the forward tape ray
and verifies that the segment stays on that side of its starting head. The
soundness proof excludes any later halt in either nonhalting case.
[BB(2) champions](https://wiki.bbchallenge.org/wiki/BB(2)#Champions)

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.Maximum.Thms
```

A boop API can state its execution conditions using `runFrom` and
`FirstHaltFrom`, with `runFor` providing the last tape for output observations.
A finite control projection can retain the read, write and move labels and
characterize which control paths lift to feasible tape runs.
