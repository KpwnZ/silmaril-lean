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

## Radius-one cellular automaton

`Silmaril.Computability.BusyBeaver.CellularAutomata.Thms` gives a
one-dimensional synchronous simulation using the alphabet-polymorphic
`Silmaril.Semantics.Cellular.RadiusOne` update on integer-indexed cells. Each cell
stores a tape symbol and can carry a live or halted machine state. The old head
cell writes its symbol while the destination cell receives the new state from
the same input row. One update represents one machine attempt. An undefined
attempt preserves the tape and leaves a halted marker at the head, fixing the
whole row for subsequent updates. Finite state and symbol types give a
`Fintype` instance for the cell alphabet. The simulation follows the standard
radius-one construction with a head and quiescent blank background.
[Lindgren and Nordahl, §3](https://www.complex-systems.com/abstracts/v04_i03_a04/)

`step_encode` and `evolve_encode` cover any starting `Config`, using
`Tape.nth` at the offset from its absolute head position.
`evolve_inputRow` specializes the simulation to a finite list starting at
cell zero, where the head starts even for the empty list.
`inputRow_eq_blank_of_outside` gives the blank exterior.
`firstHalt_evolve_iff` identifies the first appearance of a halted marker
anywhere with `Machine.FirstHaltFrom`. `hasHalted_evolve_iff_within` identifies
its presence at a given time with a first halt at or before that time.

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.CellularAutomata.Thms
```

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

## Beeping Busy Beaver

Scott Aaronson defines the signal in *The Busy Beaver Frontier*, §5.10.

> Define a beeping Turing machine to be exactly the same as one of the Turing
> machines from Section 1, except that it emits a “beep” as it exits a certain
> designated state, called the “beep state.”

> Then given a beeping Turing machine M, let b(M) be the number of the last step
> on which M beeps (or b(M) := ∞ if M beeps infinitely often), when M is run on
> an initially all-0 input tape.

The maximum in §5.10 ranges over machines with `b(M) < ∞`, so an infinite run
with a quiet suffix is eligible. Section 1 counts the final “Halt” step, and
§5.10 obtains `BBB(n) ≥ BB(n)` by designating the state from which the machine
halts. In `BeepingMachine.beepAt`, time zero is silent and attempt `n + 1` beeps
when `runFrom n` yields a live configuration in the designated state. This
counts self-loops and a halt attempt from that state. Every time after the halt
attempt is silent. [Aaronson, §1 and §5.10](https://www.scottaaronson.com/papers/bb.pdf#page=21)

For a run with zero beeps, §5.10 leaves the last-step value unspecified. The
library uses the BusyBeaverWiki's score of zero for this case. The wiki's main
definition signals on *entry* to the beep state. Its linked Rocq champion
proofs use a one-based configuration index, including the initial
configuration, and also discuss scoring a designated instruction slot. A
designated slot selects a source state and read symbol. Bram Cohen describes
nonhalting machines and selects a designated transition for his beeping
variant. His Beeping Booping variant adds a second signal. The Lean API here
implements Aaronson's single source-state exit signal. [BusyBeaverWiki, Definition and Champions](https://wiki.bbchallenge.org/w/index.php?title=Beeping_Busy_Beaver&oldid=11719) · [Cohen, *Beeping Booping Busy Beavers*](https://bramcohen.com/p/beeping-booping-busy-beavers)

`BeepingMachine.lastBeepWithin fuel` scans at most `fuel` attempts and reports
the last observed beep as `Option Nat`. Its `none` result certifies silence
through the bound. `FinalBeep t` additionally requires silence at every later
time, and `finalBeep_unique` gives uniqueness. `InfinitelyOften` quantifies
over arbitrarily late beeps and is the classical complement of
`EventuallySilent`.

The noncomputable `BeepingMachine.beepScore : Part Nat` has domain exactly
`EventuallySilent`. Membership gives a final-beep witness or a zero score
with a proof of `NeverBeeps`. `beepScore_of_quiet_after` certifies a bounded
score given a proof of the quiet suffix. `beepScore_of_haltWithin` obtains
that certificate from the existing bounded halt observation, whose correctness
uses `haltTime`. The `From` operations also support arbitrary starts.

`maxBeepScore Q Γ` is the classical maximum of the finite set of attained
scores over all transition tables and designated states of the fixed finite
types, with their given initial state and blank symbol. The empty-set default
is zero. `maxBeepScore_spec` proves attainment and the upper-bound property.
Inhabited state and symbol types always admit a machine that beeps on its
first and only attempt, so this default is unused for these inputs.

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.Beeping.Examples
```

The checked examples cover time zero, a beep on the halt attempt, a never-beeping
run with exact score zero, and a nonhalting run with a unique final beep. A
different designated state on the same infinite run yields no observed beep
at fuel one and provably arbitrarily late beeps. The examples also prove that
the maximum for one state and one symbol is one.

## Per-input Collatz machine

`Silmaril.Computability.CollatzTM.Defs` defines a deterministic single-tape
machine with 20 states and three symbols. `input n` puts the head on symbol
`2` at cell zero in state `A`, followed by `n` copies of `1` to the right.
Every other cell contains `0` (blank). The table halts on the blank after a
singleton. For a larger block it scans for parity, erases input from the right,
and builds the result to the left of the boundary. Each pair of marks
in the even case produces one mark. Each mark in the odd case produces three,
and the old boundary becomes the extra mark. The machine then installs a new
boundary at the left of the result.

`CollatzTM.run_to_next` proves that for every `n > 1` this process executes a
nonempty segment ending at the encoding of `n / 2` for even `n` and `3 * n + 1`
for odd `n`. `CollatzTM.first_halt_iff` proves that for every positive `n`, the
first-halt time exists exactly when `(collatzStep^[k]) n = 1` for some `k ≥ 0`.
A later orbit definition can transport the theorem by a pointwise equality of
its step with `collatzStep`. The blank-tape wrapper that preserves each input,
beeps, and then increments it is follow-up work. [Lagarias, §1, equation (1)](https://arxiv.org/html/2111.02635v1#S1.Ex1)

`CollatzTM.notationCode` renders this particular `A`–`T`, `0`–`2` table in the
same exchange format. `CollatzTM.parseNotation?` reads tables of those
dimensions. Import `Silmaril.Computability.CollatzTM.Thms` for the correctness
statements and run the executable examples with the command below.

```sh
lake build --wfail +Silmaril.Computability.CollatzTM.Examples
```

The first-halt counts include the final undefined instruction. The examples
check counts of 3, 17, 696, and 746 for inputs 1, 2, 3, and 6 respectively and
an insufficient bound for input 3. They compare all 60 entries after rendering
and parsing, then run the parsed table on input 3.
