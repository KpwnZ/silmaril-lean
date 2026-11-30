# Measured problem-to-beaver families

A family supplies a predicate on problem instances, a natural-valued size
measure, and a program for each instance. A separate cost model supplies the
partial, single-valued relation giving the number of transitions until the
first halt. Recognition is halting if and only if the instance is true.
An initial halt costs zero. [Definitions](../../Silmaril/Computability/MeasuredFamily/Defs.lean)

`GlobalBigO` uses one positive natural multiplier for all true instances.
`EventuallyBigO` uses one multiplier on all sufficiently large size fibers
via Mathlib's `Filter.atTop` on `Nat`. Passing from eventual to global
requires a uniform finite budget on the true instances below each cutoff.
Where the comparison function vanishes, a global bound also requires an
immediate halt. The equivalence is exact, including for infinite fibers.
The examples keep every positive size represented while making the size-zero
fiber contain arbitrarily long runs. [Theorems](../../Silmaril/Computability/MeasuredFamily/Thms.lean) · [Examples](../../Silmaril/Computability/MeasuredFamily/Examples.lean)

A polynomial clock has an explicit coefficient and degree, with budget
`coefficient * (size + 1)^degree`. Given a recognizer and a simulator
that reports whether a first halt falls at or before the deadline, the
clocked test is correct on every input exactly when the budget covers all
true instances. Polynomial bounds transport along polynomial size changes
with polynomial overhead in the original first-halt cost on true instances.
[Theorems](../../Silmaril/Computability/MeasuredFamily/Thms.lean)

The deterministic adapter counts transitions using the shared
`Silmaril.Semantics.Operational.StepsN` relation. Its executable search checks
the initial state and includes the state reached on the last unit of fuel.
A TM2 instantiation can use Mathlib's `Turing.initList` and
`Turing.FinTM2.step` with this adapter. To connect to
`StateTransition.EvalsTo`, relate a sized path to evaluation at `some final`
and require `step final = none` at that endpoint. This counts transitions
into the terminal configuration. [Adapter](../../Silmaril/Computability/MeasuredFamily/StepMachine/Thms.lean) · [Mathlib TM2](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/TuringMachine/Computable.lean)

The checked cost bound concerns the abstract model's primitive transitions.
A standard `P` upper bound for an encoded language would additionally require
a fixed input encoding with efficient validation or decoding, a uniform compiler
whose time and output length are polynomial in the encoding length, and an
efficiently computed size that is polynomially bounded in that length. A fixed
machine would have to compute and enforce the clock effectively and simulate
up to its deadline with polynomial overhead in the encoding length, generated
program length, and budget. These are obligations for a concrete instantiation.
