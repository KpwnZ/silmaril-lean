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
