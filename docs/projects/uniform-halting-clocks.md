# Uniform halting clocks for natural-number inputs

A language is a predicate on `Nat`. The machine receives the canonical input
word on its input stack. Binary uses `Nat.bits` in least-significant-first
order. Unary uses one `true` per successor. Both use the empty word for zero.
At `2^k` the measured lengths are `k + 1` and `2^k`, respectively. All bounds use
the length of the selected encoding and cover every natural-number input.
[Definitions](../../Silmaril/Computability/UniformHaltingClock/Defs.lean) ·
[Size theorems](../../Silmaril/Computability/UniformHaltingClock/Thms.lean)

A witness uses one fixed program from the pinned Mathlib TM2 model and supplies
finiteness for every stack alphabet. Time counts TM2 label transitions, including
the transition to the terminal configuration. The Boolean answer is a function
of the terminal finite-control state. The measured family varies the input to
this fixed code. There is no input-dependent program generator. A clock
`C * (size + 1)^d`, or `2^(C * (size + 1)^d)`, covers only accepting inputs
for a recognizer and every input for a decider. The bounded test includes the
configuration reached on the final tick.
[Pinned TM2](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/TuringMachine/Computable.lean) ·
[Measured families](measured-program-families.md)

`hasClockedRecognizer_iff_hasTimeDecider` applies to either budget form, for a
specified encoding. The decider-to-recognizer direction is unconditional for
this model. The checked `acceptOnly` transformation redirects each rejecting
halt to a self-loop and preserves each accepting first halt at exactly the
same transition count.
[Theorem statements](../../Silmaril/Computability/UniformHaltingClock/Thms.lean)

For the forward direction, `ClockedSimulation` certifies one fixed target
program for a particular source and clock. The first phase on each input
constructs the numeric deadline as a unary tally. The second phase halts with
the exact bounded test result, including on timeout. Their total transition
count is bounded by a polynomial in `size + fuel`. The checked overhead theorem
absorbs that polynomial into a clock of the original kind. The equivalence
uses a `ClockCompiler` supplying these certificates for every source and clock.
A single certificate suffices for `hasTimeDecider_of_clockedSimulation`.
The library proves the TM2 transformation and a representative clock-and-scan
implementation. General forward closure in TM2 remains a hypothesis, and the
statements concern canonical Nat inputs. A result about the corresponding
standard word-language classes would also need to account for noncanonical
words and the comparison with the chosen standard machine model.
[Closure contract](../../Silmaril/Computability/UniformHaltingClock/Defs.lean) ·
[Forward proof](../../Silmaril/Proofs/Computability/UniformHaltingClock/Equivalence.lean)

The example recognizes inputs with even encoded length. Its source halts on
members at exactly `size + 1` and loops on odd lengths. The clock constructor
builds the tally in `size + 1` transitions. A second scan consumes it in another
`size + 1` transitions and returns the parity, for both encodings. The scanner
can use the tally itself because its source depends only on input length.
[Checked example](../../Silmaril/Computability/UniformHaltingClock/Examples.lean)

```sh
lake build --wfail +Silmaril.Computability.UniformHaltingClock.Thms \
  +Silmaril.Computability.UniformHaltingClock.Examples
```
