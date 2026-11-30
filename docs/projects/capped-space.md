# C8 deterministic capped-space decision

[`CappedSpace.Thms`](../../Silmaril/Computability/CappedSpace/Thms.lean) uses
the primitive `StepsN` relation. The caller supplies the initial configuration
and a deterministic `step`. `none` denotes a halt, at which point `accept`
distinguishes accepting from rejecting outcomes. For fixed input, the
configuration must include every mutable component that affects future steps.

`RespectsCap` bounds the peak over all configurations in the run, including
the initial and final configurations. `simulate` checks the current space
first and returns `false` on overflow, a rejecting halt, or exhaustion at a
configuration with an outgoing transition. A halt reached after exactly the
given number of transitions still gets its space and acceptance checks.

A run of length `k` to a halt has `k` pre-halting configurations and one
halting configuration. If two positions had the same configuration, the
deterministic suffixes from there would have to halt after the same number of
steps, which the differing positions rule out. An injection from the capped
configurations into `Fin count` therefore gives `k + 1 ≤ count`. The decider
runs with `count - 1` transition fuel. A bound of zero means that there is no
in-cap initial configuration. `decide_eq_true_iff` characterizes acceptance
with no length bound in the specification. The coding is proof data and the
simulator keeps no table of visited configurations.

[`CappedSpace.Examples`](../../Silmaril/Computability/CappedSpace/Examples.lean)
uses a unary work buffer with an unbounded configuration type and an explicit
finite code at each cap. The run from a one-cell buffer accepts under cap two.
Under cap one it overflows in the middle, even though its initial and final
configurations fit.

## Instantiating a deterministic Turing machine

Fix a machine with finite control `Q`, a fixed work alphabet `Γ` with a blank,
one semi-infinite work tape, and a read-only input `x` of length `n` with two
endmarkers. Fix a cap `s ≥ 1` on the length of the visited work prefix. Count
the starting work cell as visited, so cap zero rejects at initialization.
Keep `x` fixed as a parameter of the initial configuration and transition
functions. The configuration contains the control state, the input head
position in `Fin (n + 2)`, the visited prefix length `r`, the work head position
in `Fin r`, and exactly `r` work symbols. After a move to work index `j`, extend
the prefix with blanks to length `max r (j + 1)`. `space` returns `r`. The extent
remains part of the encoding even when all previously written cells become
blank. Use `none` at halts and set `accept` from the control state.

For capped configurations, code the work head in `Fin s`, the extent in
`Fin (s + 1)`, and the tape as `s` symbols padded with blanks. The extent
recovers the original prefix from the padded symbols. Enumerate the control
states and symbols and use a mixed-radix code for the tuple. This gives a
`CapBound` with `count = |Q| × (n + 2) × s × (s + 1) × |Γ|^s`. Supply the
initial configuration and show that the chosen TM's primitive transitions
and terminal observations agree with these functions.

For a CSLib adapter, `Cfg.core` identifies the state read by the transition
table, including the input head and excluding the write-only output. Use a
finite tape representation and track visited extents in that core. An
adapter needs a computable transition table implementing the live-step rule
in `MultiTapeTM.step_of_state` and must return `none` at a CSLib halt, where
the native relation has a self-loop. Its acceptance test must be determined
by the retained state. [CSLib configuration bounds](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/cslib/Cslib/Computability/Machines/Turing/MultiTape/ConfigBound.lean) · [CSLib deterministic steps](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/cslib/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean)

A space analysis of an implementation requires read-only access to `x`,
an initialization and overflow check in bounded workspace, and an effective
transition and acceptance test using `O(s + log(n + 2))` writable bits for the
fixed machine. In particular, the implementation must detect a move beyond
the cap using the head and extent, without materializing an unbounded
successor. It must keep only the current configuration and transition
scratch space, and compute and decrement a binary fuel counter within
`O(log(count + 1))` bits. For the displayed bound this is
`O(s + log(n + 2))`, including the input head index. With a polynomial cap
that can itself be computed within polynomial workspace, these are the
conditions for a PSPACE implementation. The Lean theorem verifies the Boolean
decision at the finite configuration bound. The TM encoding and workspace
analysis above are the instantiation path.
