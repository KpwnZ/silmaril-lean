# Default categorical reflection for LambdaSSA and LetIter

**Default completeness fails for both calculi.** Each public witness combines
universal categorical validity with inequivalence at the original typed
endpoints. Both model classes use `Type 1` objects, `Category.{0}` homs,
typing coherence, a central unit, and equality-induced tensor comparison
in strong Elgot Freyd models.

- LambdaSSA's `flatRequest_valid_and_arrow_ne_moved` uses the singleton Unit
  input and Unit exit and the signature with one Unit-to-Unit request. The
  request can have any interpretation admitted by `Valid`. The two regions
  move its binding across a two-label CFG. Their arrows are distinct in
  standard `Paper.TypeCategory`, whose `ofRegion_eq_iff` recovers `Paper.Eqv`.
  [Typed witness and theorem][ssa] · [Model class][ssa-valid] · [Quotient equality][ssa-quot]
- LetIter's `directAbort_valid_and_not_equiv` uses two effectful Unit-to-empty
  instructions indexed by `Bool`. The endpoints have empty free and bound
  contexts, result type Unit, and effect upper bound `true`. The independent
  purity test is `false`. `RepairedLocallySmallValidity` requires primitive
  interpretations to respect that test. The endpoints satisfy this validity
  predicate and fail exact `LocallyNameless.Equiv`.
  [Typed endpoints][iter-defs] · [Witness theorem][iter] · [Model class][iter-valid]

For a small LetIter signature, `abortClass_eq_iff_repairedLocallySmallValidity`
characterizes validity by the opt-in abort-sequencing class at each effect
bound. It covers the full term grammar with an empty free context and any
bound context. With a top effect, `defaultReflection_iff_abortSequence`
identifies the necessary and sufficient law for the default relation across
these fibers. [Repaired completeness][iter-repaired] · [Default criterion][iter-criterion]

The remaining entry-let errata gap is the product-destructuring counterexample
to the unary `WithEntryLet` repair. The same typed pair is separated by that
repair and derived by the sound `WithBoundEntryEta` extension. Completeness
of a repaired LambdaSSA quotient still requires reflection from a coherent
free model at all typed input and ordered-exit interfaces.
[Thesis region errata][errata] · [Product separation][product] · [Once-bound soundness][bounded]

```sh
lake build --wfail \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.EntryLet.Obstruction.Categorical.Validity.Thms \
  +Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Validity.Thms \
  +Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Default.Thms
```

[ssa]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Categorical/Validity/Thms.lean
[ssa-valid]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/Reflection/Defs.lean
[ssa-quot]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Category/Singleton/Thms.lean
[iter-defs]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Validity/Defs.lean
[iter]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Validity/Thms.lean
[iter-valid]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Category/Model/LocallySmallValidity/Defs.lean
[iter-repaired]: ../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Model/Thms.lean
[iter-criterion]: ../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Model/Default/Thms.lean
[errata]: https://github.com/imbrem/thesis/blob/09a691746691c4871e45fa2dd601f5efa13f4556/papers/isotope/ERRORS.md#entry-let-sequencing-for-regions
[product]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Comparison/Thms.lean
[bounded]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Thms.lean
