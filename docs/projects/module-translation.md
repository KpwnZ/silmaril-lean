# Typed module translation and linking

A body family assigns a Lean type of bodies to each function signature in a
chosen vocabulary. An interface fixes the named type, state, import, and
definition declarations. Each definition slot determines both its symbol and its
body's signature. A module supplies a body at each slot and offers a dependent
lookup by name. Type names and state names have separate namespaces. Imports and
definitions share a namespace, with uniqueness checked by
`Interface.WellFormed`. This profile represents one declaration per symbol.
[Definitions](../../Silmaril/Semantics/ModuleTranslation/Defs.lean) ·
[Theorems](../../Silmaril/Semantics/ModuleTranslation/Thms.lean)

## Translation and its evidence

- `B ⟶ C` relates source and target syntax at each signature. `Module.rel`
  applies that relation at every slot of an identical interface. Its composition
  law assembles the chosen intermediate bodies into a single intermediate
  module. A syntactic witness records membership of a proposed pair.
- `Alignment.Checked` validates a proposed source-to-target slot selection
  for one entry. It checks interface well-formedness, holds type and state
  declarations fixed, and requires each reachable row to match the renamed
  symbol, exact signature, and ABI. A supplied contract check compares the
  required and provided contracts in that order. Its semantic interpretation
  must show that the provider admits every required call and meets the required
  guarantees. At a reached definition the selected body pair must also be in
  the syntactic relation. The row check
  reflects when signature and ABI equality and the contract and body tests are
  decidable. A source row can go unmatched outside the checked set.
- `Function.ReachCertificate` establishes reachability within the supplied
  graph using the existing reflexive-transitive closure. The execution adapter
  projects actual source steps to paths in this graph. This includes indirect
  targets and unresolved transfers when the execution model can take them. A
  static graph certificate alone supports claims about its graph.
  [Function relations and coverage](function-relations.md)
- `Execution.sim` builds the existing `OpSim` with membership of the active
  source row as an invariant. The adapter proves entry matching, step coverage,
  and local proofs for steps, observations and undefined behaviour using the
  reached row checks. Every admitted source step is matched by a finite target
  path from each related target state. Every admitted source finite observation
  has a target occurrence in the shared observation alphabet. The target
  occurrence is existential per source occurrence. This direction transfers
  possible source undefined behaviour to possible target undefined behaviour.
  Target-to-source refinement, progress, divergence and ordered effect traces
  require the corresponding semantics and proofs.
  [Operational simulation](../../Silmaril/Semantics/Operational/Policy/Thms.lean)

The λRTL fixture uses an acyclic region's exit label and argument as the
observation. Its execution adapter uses the checked λRTL/lexical λSSA agreement
under `NoClobber`. The reflected row example checks a lowered definition at its
renamed symbol and rejects a wrong ABI and a missing import.
[Lean checks](../../Silmaril/SSA/LambdaRTL/ModuleTranslation/Checks.lean) ·
[Agreement theorem](../../Silmaril/SSA/LambdaRTL/Thms.lean)

## Tagged families and linking

For a fixed signature vocabulary the objects are body families and the homs are
pointwise `SetRel`s. The Lean category uses the existing diagonal, composition
and associativity. Each hom has the pointwise inclusion order and complete
lattice. Horizontal composition is monotone in both arguments. These laws
give the mathematical locally posetal 2-category, with a unique 2-cell for
each inclusion. The Lean API exposes the category, hom orders and monotonicity.

The binary coproduct in this category is the pointwise tagged sum. The graph
injections and `desc` satisfy both restriction equations and uniqueness.
The induced map preserves identity and composition, is monotone, and commutes
with the injections. If an IR renames or weakens bodies, supply the body maps
at the unchanged signatures and show that each related pair stays related
after those maps. `Respects.tagged` combines these hypotheses and the induced
map is the graph of the two maps acting on their own branches. The coproduct
compares alternative syntax at each signature. Symbol resolution, placement,
import discharge, and execution feedback each require separate linking
evidence.

A `LinkSpec` supplies a relation on two inputs and an output for each
admissibility witness chosen by the client. Its existential projection
records which triples have at least one witness. To bound all accepted outcomes
by a semantic relation, prove the bound for each witness
(`LinkSpec.rel_le_iff`). Associativity for an actual linker would require
agreement on intermediate visibility, resolution, placements and open ports,
and on the execution interpretation of any feedback or initialization that it
introduces. An empty-module identity requires neutral placement and preserved
visibility. The existing FunctionBag kernel checks exact cross-owner resolution
and collective placement, then flattens under the selected witness. In
recursive RVSDG and cyclic λRTL, feedback and plugging already have their own
semantics.
[FunctionBag kernel](https://github.com/hiloopai/silmaril-lean/pull/5652) ·
[RVSDG partial linking](../../Silmaril/SSA/RVSDG/Interprocedural/Runtime/Recursive/PartialLink/Thms.lean) ·
[λRTL packet linking](../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Thms.lean)

## Cross-vocabulary translation on a fixed cut

`CrossVocabulary.Syntax` specifies a sort vocabulary and two families indexed by
ordered input and output profiles. One family carries declaration payloads such
as ABI and contract evidence, and the other carries bodies. An arrow specifies a
sort relation and two supported relations on dependent pairs of a profile and
its payload. `Profile.rel` lifts the sort relation position by position and
preserves both arities. Its lift preserves composition exactly because the type
witnesses at independent positions assemble into one middle profile.

Arrow identities and composition use the `SetRel` diagonal and composition.
The body composite uses one middle profile and body, and the declaration
composite uses one middle profile and declaration. Inclusion compares all three
relations, and composition is monotone in both arguments. Forgetting the
declarations and bodies gives a functor to Mathlib's `RelCat`. A sort map can be
taken from a typed renaming such as MLIR's `Signature.Hom.sort`; its graph lifts to
the graph of the induced profile map. Given dependent body and declaration maps,
`Arrow.graph` constructs the corresponding syntax arrow. `Arrow.graph_along`
recovers the existing body graph after `BodyFamily.reindex` along the profile map.
On an unchanged interface, `Fiber.module_rel_diagonal` specializes the test to
`Module.rel`. An institution comorphism also needs a signature functor and
natural sentence and model transport satisfying the satisfaction condition.
[Definitions](../../Silmaril/Semantics/ModuleTranslation/CrossVocabulary/Defs.lean) ·
[Theorems](../../Silmaril/Semantics/ModuleTranslation/CrossVocabulary/Thms.lean) ·
[MLIR signature maps](../../Silmaril/SSA/MLIR/Signature/Defs.lean) ·
[Institution comorphisms](../../Silmaril/Logic/Institution/Morphism.lean)

`BagShape` fixes the ordered owner/slot IDs, symbols, closed wires, import and
export cut records, and type and state names. `Bag.rel` checks the actual
declared type or state sort at each named slot and the declaration payload at
every port. A definition checks its body and declaration at the same two
profiles. Equality of the cut preserves where a wire goes. ABI-correct
handoff along that wire, import replies, state interpretation, cut validity,
and effect or residual coverage require client evidence.
`BagShape.ofFunctionBag` enumerates `Shape.members` by position, attaches the
specified definition symbol to each `FunctionId`, and retains the wires and
each port's cut and symbol. `Bag.ofFunctionBag` reads each body at its original
member ID and passes full import and export rows to the typed port elaborators.
Aliases retain distinct export slots. Residuals, effect coverage, validity, and
placement evidence stay with the original bag and its witnesses.
[Call-component cuts](../../Silmaril/Semantics/CallComponent/Defs.lean) ·
[FunctionBag kernel](https://github.com/hiloopai/silmaril-lean/pull/5652)

A composite of whole-bag relations supplies one actual middle bag and therefore
is included in the whole-bag lift of the composite arrow. The reverse inclusion
requires the declaration and body witnesses at each definition to share their
middle profile. `Bag.rel_comp_of_graph` guarantees that when the first sort
relation is the graph of a function. Type, state, and port witnesses already
compose at a common slot, and freely assembled rows form the middle bag.
If the client imposes additional constraints across rows, such as ABI checks
between a wire and its endpoints, it must show that the assembled witnesses
satisfy them.

Above a fixed sort relation, `Arrow.Over` has the product complete lattice of
its two supported relations. Bottom admits no declaration or body pairs while
retaining the fixed sort relation. Top allows all pairs at related profiles.
Joins act pointwise. The bag lift of a join can mix alternatives across rows
or between a definition's declaration and body. A union of whole-bag relations
chooses one alternative for the whole bag.
With varying bases, inclusion additionally compares the sort relations.
These laws are for ordered carriers, with no permutation or linking quotient.

The arithmetic fixture starts from a valid two-owner `FunctionBag.Bag` with two
ambient exports and compiles its typed view.
Its 8-bit increment lowers to nested lexical lets with a constant and
addition. Its 16-bit square lowers an isolated arithmetic region to an inner
lexical let with multiplication. The source family contains all typed
`Arith.Block` values at single-result profiles and is empty at other result
arities. The compiler is total on that family and the bag theorem checks
every row. The fixture also rejects a wrong export ABI and exhibits two
individually composable relations with incompatible middle profiles. The
existing `Block.toLambdaSSA_hasType` supplies target typing.
`Block.toLambdaSSA_eval_iff` separately gives the exact per-block return for
every typed input. The bag graph theorem establishes syntactic membership.
[Lean checks](../../Silmaril/SSA/MLIR/Arith/ModuleTranslation/Checks.lean) ·
[Arithmetic typing and evaluation](../../Silmaril/SSA/MLIR/Arith/Thms.lean)

## Coordination with the institutions and IR adapter audit

`BodyFamily.reindex` precomposes with a function on signature indices. It is a
contravariant reindexing functor on the body categories, with strict
identity/composition, monotonicity and preservation of the tagged
construction. A forward translation of a specific type system still has to
supply its type and profile maps and preserve typing and interpretation.
For example, reuse MLIR's existing typed dialect signature morphism and
lambda-SSA's type-former APIs. Mapping a signature may identify types or
profiles, which affects symbol identity and any intended exact lookup law.
A total or Grothendieck construction over a chosen base of typed interfaces
requires a functorial or pseudofunctorial restriction of the actual modules,
relations and interface evidence along its arrows. An equipment additionally needs vertical maps and
compatible horizontal cells with the required restriction and extension
structure. The fixed-fiber laws here establish only the reindexing of body
families along index functions.
[MLIR signature category](../../Silmaril/SSA/MLIR/Signature/Defs.lean) ·
[SSA types](../../Silmaril/SSA/Isotope/Types/Defs.lean)

| Existing representation | Evidence to align in the adapter audit |
| --- | --- |
| Function decomposition and FunctionBag | Declare a map from scoped IDs or slots to typed declarations, with separate alias and visibility conventions. Preserve exact entry, extent, provenance, effects, and ABI handoff evidence. A snapshot of ELF extents or regions supplies candidate bodies and residual material. A typed link additionally needs resolution, relocation and placement, coverage, and calling-convention proofs. |
| λSSA and RTL | Reuse typing contexts and exit signatures and the existing SSA-form RTL translations. Fix calling convention, register and memory state, and the effect and observation profile before lifting an RTL proof. The fixture covers only the lexical and overwriting readings of an acyclic body with a shared observation. |
| RVSDG | Reuse typed ports, captures, globals and recursive definitions in `Omega` and `ModuleRegion`. Identify which imports and exports are cut ports and preserve initialization order, state tokens, and recursive call outcomes under any named view. |
| MLIR | Reuse `FuncOf` and its named ordered module table. Record any additional dialect-specific symbol scope, region signature, or global/state semantics before flattening it to this interface. |

The institutions work needs the category of admissible signature maps and
the variance of sentence and model transport. Agree on observations and
contract satisfaction first, then prove the satisfaction condition and
naturality for the selected morphism or comorphism. Reuse the existing
`ClassicInstitution` or room functor and its map API.
[Institution definitions](../../Silmaril/Logic/Institution/Defs.lean) ·
[RTL translations](../../Silmaril/Machine/RTL/Thms.lean) ·
[RVSDG modules](../../Silmaril/SSA/RVSDG/Interprocedural/Defs.lean) ·
[MLIR modules](mlir-function-modules.md)

The datetime bag already checks the relocated `computeYMD` call through the
`validJulianDay` return and preserves the open `datetimeError` port. For a
typed adapter, reuse the existing binding, state handoff, and ordered memory
trace proofs. Agree on a typed view of the i64-to-C-int contract and on the
open port before extending coverage to the caller's prefix and continuation.
The ordered datetime institution supplies a separate SQL outcome model. A
bridge to it needs host replies, clock and timezone behaviour, statement cache,
and error observations.
[Datetime bag and call cut](https://github.com/hiloopai/silmaril-lean/pull/5673) ·
[Ordered datetime observations](https://github.com/hiloopai/silmaril-lean/pull/5620)

## Checks

```sh
lake build --wfail +Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks
make check CHECK_TARGETS='+Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks'
```

```sh
lake build --wfail +Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Thms \
  +Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks
make check CHECK_TARGETS='+Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks'
for mod in Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Defs \
  Silmaril.Proofs.Semantics.ModuleTranslation.CrossVocabulary.Basic \
  Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Thms \
  Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks; do
  SILMARIL_REPLAY_MODULE="$mod" lake env lean tools/compiler-explorer/Replay.lean || exit
done
```
