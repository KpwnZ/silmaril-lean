# FunctionBag collection linking

`PackedBag` pairs a `Shape` with its existing dependently typed `Bag`. The adapter fixes ABI,
effect, body and residual types across the inputs and outputs, and takes one `LinkPolicy` for
the whole fold. `appendBags` collects the two inputs' payloads and `binaryLink_iff` characterizes
exactly the outputs of `LinkWitness.flattenBag` at a valid combined cut. The validity guard
checks the combined cut, and `binaryLink_output_valid` follows from landed flattening validity.
The graph existentially projects out bindings and placement. Operational coverage, ABI handoff
and obligations spanning several placements remain with the client. The fixed-cut
cross-vocabulary lift acts at a different interface. [Landed FunctionBag](https://github.com/hiloopai/silmaril-lean/pull/5652) · [Cross-vocabulary lift](https://github.com/hiloopai/silmaril-lean/pull/5746) · [Definitions](../../Silmaril/Semantics/FunctionBag/LinkCollection/Defs.lean)

| Input | Judgment | Coherence |
| --- | --- | --- |
| List | Right-associated relational fold with an unchanged singleton and no empty outcome. A two-element list invokes the binary relation once. | `listFold_perm_iff` characterizes agreement across every permutation by relational associativity and commutativity. |
| Multiset | Any ordering with exactly the supplied counts can witness an outcome. | `multisetLink_coe_iff` recovers the outcomes of each representative when the permutation laws hold. |
| Set | Any finite list whose members are exactly the supplied set can witness an outcome. | `listFold_support_iff` adds relational idempotence for agreement across all multiplicities. `supportLink_multiset_iff` then recovers the outcomes of every multiset with that support. |

`Idempotent` means that linking an object to itself admits exactly that object. This gives
`listFold_dedup` in combination with the permutation laws. The existential multiset and set
judgments are defined for any binary link. Their outcomes can exceed those of a particular
representative when coherence fails. The checked FunctionBag example uses an ordered inventory,
so its reverse schedule cannot produce the same exact bag. The addition example retains
multiplicity at the multiset level. Support linking can use extra copies to attain a sum
unavailable at particular counts. [Theorems](../../Silmaril/Semantics/FunctionBag/LinkCollection/Thms.lean) · [Checked examples](../../Silmaril/Proofs/Semantics/FunctionBag/LinkCollection/Examples.lean)

`relation_lattices` and `functionBag_lattices` use Mathlib's powersets, pointwise lattice of
witness proposals and lower interval of subrelations of the witnessed graph. Inclusion orders
proposals by admitted outcomes. Joins collect alternatives and meets keep shared alternatives.
The monotonicity theorems enlarge the supplied link or witness relation. Exact support is a
fixed input to each judgment. The maximum example changes the outcome by adjoining a larger
input. The unrestricted top can admit duplicated owner slots, which the witnessed graph
excludes. The Boolean example joins two associative single-valued graphs and obtains a join
that fails both properties. The collection laws are premises on a supplied relation, including
when it comes from the FunctionBag adapter. [Theorems](../../Silmaril/Semantics/FunctionBag/LinkCollection/Thms.lean) · [Checked examples](../../Silmaril/Proofs/Semantics/FunctionBag/LinkCollection/Examples.lean)

```sh
lake build --wfail \
  +Silmaril.Semantics.FunctionBag.LinkCollection.Defs \
  +Silmaril.Proofs.Semantics.FunctionBag.LinkCollection.Basic \
  +Silmaril.Semantics.FunctionBag.LinkCollection.Thms \
  +Silmaril.Proofs.Semantics.FunctionBag.LinkCollection.Examples
for module in \
  Silmaril.Semantics.FunctionBag.LinkCollection.Defs \
  Silmaril.Proofs.Semantics.FunctionBag.LinkCollection.Basic \
  Silmaril.Semantics.FunctionBag.LinkCollection.Thms \
  Silmaril.Proofs.Semantics.FunctionBag.LinkCollection.Examples; do
  LEAN_NUM_THREADS=1 SILMARIL_REPLAY_MODULE="$module" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit
done
```
