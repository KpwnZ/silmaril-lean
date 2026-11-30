# Divergence observations for SC LetParIter iteration

Import `Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms` for the
[typed SC bridge][bridge]. It uses the same two-thread, one-cell, one-mutex world
as the [finite LetParIter model][finite]. The seed runs once. Each body call
returns a result on the left or supplies a new loop input on the right.

At this boundary each seed or body call has a `Round` presentation. A round
can offer a silent value, an atomic SC step with a value, or several choices.
The SC instruction presentation uses the existing `Concrete.Store.step`
relation. Identity is silent. Loads, stores, acquire and release are visible
when enabled, including successful atomics whose stores happen to agree.
Visible observations record input and output stores. They carry no opcode,
thread tag, or intermediate value.

## Observations and scheduling

The [machine][machine] has four observations relative to an initial store.

- A finite return has a final store and value. The finite projection first
  generates open words by inductive paths to a return, then applies Brookes
  stuttering and mumbling. Silent and terminal steps contribute identities to
  this finite projection. The singleton observation uses the existing
  `Behavior.completes`.
- A productive observation is the family of literal finite prefixes of a
  raw visible word. One infinite path must witness the entire family and
  contain visible steps beyond every bound. Prefixes grow by list-prefix
  order and `prefix_runs` checks store continuity after erasing silent steps.
- Silent divergence is a finite visible prefix with an infinite silent tail
  on the same path. The empty visible prefix is possible. Infinite paths
  thread one shared store through every step, with no open gaps or Brookes
  closure. The witness classification is
  `Machine.InfiniteRun.productive_or_eventually_silent`.
- No behavior means no closed finite return and no infinite path. A blocked
  acquire in isolation is an instance. Finite stuck prefixes have no
  separate observation.

Parallel takes one enabled branch step at a time. A finished branch has no
further steps and its value waits for a partner. A pair requires a finite
return path in each branch. This is a may-scheduling model. A schedule can
starve an enabled branch and there is no fairness or must-termination
condition. Different runs of one nondeterministic machine can yield different
kinds of observation.

## Finite agreement and scope

`Machine.completed_iterate` proves that the independently generated finite
paths, after closure, give the old `Behavior.iterate` with the projected seed
and body. The proof uses induction on paths in one direction and leastness
of the old finite iterator in the other. `completed_denote_iter` transfers
the equality to the actual `LetParIter.denote` clause for a typed `.iter`,
when the round projections agree with the denotations of its seed and body at
the supplied environment. The equality covers every complete open word and
result at that interface, hence also singleton store observations.

Round presentations are supplied at the semantic boundary. A body that takes
several primitive steps per call generally needs richer control than a
single round. The scheduler composes machines and the parallel theorem
checks the return requirement. The finite agreement theorem is for the
iteration boundary. There is no new generic syntax interpreter, equation
soundness theorem, or Elgot instance.

The [regressions][regression] check a typed load loop with arbitrarily many
visible reads, a typed pure feedback loop with an empty visible prefix,
a writer that finishes while the loop reads the new store forever, and
absence of a paired return in both models for that typed parallel term.
They also construct a finite path for the existing typed returning-load
example and prove agreement with its old denotation. A held mutex supplies
the blocked-acquire case.

## Checks

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Axioms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterDivergence.lean
```

The [axiom audit][audit] checks transitive dependencies of the bridge,
machine theorems and regressions against `propext`, `Classical.choice`
and `Quot.sound`.

[bridge]: ../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Thms.lean
[finite]: brookes-letpariter.md
[machine]: ../../Silmaril/Semantics/Brookes/Divergence/Defs.lean
[regression]: ../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Regression.lean
[audit]: ../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Axioms.lean
