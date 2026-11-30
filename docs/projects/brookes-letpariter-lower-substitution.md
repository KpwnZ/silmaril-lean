# Total silent SC substitution images

Import [`Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms`][transport].
The theorem `lower_pure` proves that a typed SC term satisfying
`Parallel.Pure (⊥ : Bool)` lowers to a machine with a `SilentReturn`
certificate at every free and bound environment. The certificate fixes
the returned value and the number of steps. Every intermediate control
has an enabled step, every outgoing step is silent and spends one unit
of the budget, and the final control returns the prescribed value.
This is independent of the starting store and the order of parallel steps.
In this SC signature, identity is the only pure instruction. The
`Parallel.Pure` grammar excludes feedback, even a loop with a silent body.

- `SilentReturn.noInfinite` rules out infinite runs from a certified control.
- `SilentReturn.completed` identifies its completed open words with an
  ordinary Brookes return.
- `SilentReturn.observationsLE` compares two certified machines, in either
  direction, at the same result. This applies to a substitution image
  and its immediate value considered as separate machines.
- `lower_bsubst_returning` proves equality of the entire canonical
  machines when every substitution image lowers to `Lowered.returning`
  its corresponding bound-environment value.
- `completed_lower_bsubst` extends the substitution equation to images
  with a `SilentReturn` certificate at their corresponding values, for
  all completed open words and typed results.
- `completed_lower_letBeta` gives the same finite observation equality
  between canonical lowering of a let and of its instantiated body, under
  a `SilentReturn` certificate for the right-hand side.

A variable returns immediately. Instantiating it with the pure term
`let₁ unit unit` produces a canonical entry that must first take a
silent dispatch, so the two `Lowered` values differ. The general
substitution and let-beta theorems in this module concern completed
words. A raw-divergence proof for arbitrary total silent images needs
a step comparison that composes through bind, parallel scheduling, and
feedback while preventing the erasure of an infinite run. In particular,
a newly invoked feedback body can reset its local image budget only
after a matched feedback step. See the [ranked simulation interface][simulation].

The [consumer regression][regression] checks a parallel identity,
a let-beta body with a load and store, immediate substitution under
a binder, a silent dispatch with different canonical machines, and a
loop rejected by `Parallel.Pure`. The [audit][audit] checks the
transitive axioms of the public statements and all five regressions.
The audit imports the regression module, so the same Lake target
covers both in scoped and full CI.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Axioms'
```

[transport]: ../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Thms.lean
[regression]: ../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Regression.lean
[audit]: ../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Axioms.lean
[simulation]: https://github.com/hiloopai/silmaril-lean/pull/5865
