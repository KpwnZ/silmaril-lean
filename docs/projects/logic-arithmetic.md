# Arithmetic and set theory

| Entry point | Definitions and results |
| --- | --- |
| `Silmaril.Logic.Arithmetic.Defs` / `.Thms` | Scoped first-order arithmetic, classical natural-deduction proof trees, Q and PA, standard-model soundness and proof reconstruction for closed quantifier-free formulas and their existential closures. |
| `Silmaril.Logic.Arithmetic.Hierarchy.Defs` / `.Thms` | Bounded matrices, alternating prenex blocks at every finite level, standard realization, padding and negation duality. |
| `Silmaril.Logic.Arithmetic.Soundness.Defs` / `.Thms` | Native derivability, soundness and consistency, with criteria for obtaining Σ⁰₁ soundness from ω-consistency. |
| `Silmaril.Logic.SecondOrderArithmetic.Defs` / `.Thms` | Two-sorted finite syntax, independent subsystem proof trees, general Henkin structures and standard ω-structures, subsystem inclusions, soundness under explicit axiom assumptions, and native transport for the common Hilbert fragment. |
| `Silmaril.Logic.Arithmetic.Institution.Thms` / `.Graph.Thms` | Designated standard rooms, proof-relevant PA compilation into full SOA, and satisfaction and entailment in the heterogeneous graph. |
| `Silmaril.Logic.ArithmeticToSecondOrder.Examples` | A proof-producing compiler from closed PA derivations to full second-order arithmetic (`Z2Full`), with an injective sentence translation and a commuting Q interpretation. |
| `Silmaril.Logic.SetTheory.Defs` / `.Thms` | Independent scoped ZF/ZFC calculi, model soundness, Lean-relative consistency, and exact provability correspondence with the named common Metamath fragment. |

Here **Q** is Robinson arithmetic, **PA** is Peano arithmetic, **ZF** is
Zermelo–Fraenkel set theory, and **ZFC** adds choice. **Second-order arithmetic**
has number variables and set-of-number variables. A **Henkin structure** supplies
separate number and set carriers; an **ω-structure** fixes the numbers to ℕ.

```mermaid
flowchart LR
  Q["Q proof trees"] --> PA["PA proof trees"]
  PA --> Z2["Full second-order proof trees"]
  RCA["RCA₀"] --> ACA["ACA₀"] --> Z2
  ZF["Scoped ZF"] --> ZFC["Scoped ZFC"]
  Common["Named ZFC common fragment"] <--> Native["Native Metamath common fragment"]
  Common --> ZFC
  ZFC --> Model["ZFSet model in Lean"]
```

The arithmetic compiler translates actual finite derivations. It handles
classical logic, equality, quantifiers and arbitrary PA induction. Its target is
full second-order arithmetic, not RCA₀. `sentence_injective` proves that distinct
source sentences remain distinct, and `sentence_eval` proves agreement with
standard arithmetic truth. `peanoToSecondOrder` packages the compiler as an
arrow in the arithmetic-capable inference-system category; its Q interpretation
commutes on syntax and proof data.

For a compact arithmetic example, `Arithmetic.paLeftZeroAdd` (in `Arithmetic.Examples`) stores an
induction proof of `∀ x, 0 + x = x`. The examples in
`Arithmetic.Completeness.Examples` reconstruct Q proofs of `3² + 4² = 25`,
`7 · 8 ≠ 55`, and an existential square-root statement. These use arithmetic
axiom constructors and inference rules. They are useful checks that the proof
families have concrete inhabitants.

## Arithmetical hierarchy and ω-consistency

`Hierarchy.Sigma level arity` and `Hierarchy.Pi level arity` store exactly
`level` alternating nonempty blocks, beginning with ∃ and ∀ respectively.
Level zero stores a `BoundedFormula`, whose quantifiers compare a fresh variable
with an outer-scope term. `Prenex.toFormula` compiles to the scoped native
`Formula`. The strict-order atom `s < t` expands as `∃ z, S(s)+z=t`, and
`s ≤ t` can be expressed as `s < S(t)`. Bounded ∀ and ∃ compile with implication
and conjunction guards. Block counts refer to the bounded presentation, so the
existentials inside the order expansion do not contribute to the level.

`Prenex.Realize` interprets the presentation over standard ℕ, and
`Prenex.eval_toFormula` connects it to native satisfaction. `IsSigma` and `IsPi`
require the native formula to be the actual expansion of a presentation.
`IsSemanticallySigma` and `IsSemanticallyPi` instead quantify over presentations
with equivalent standard satisfaction at every assignment. In this saturation,
vacuous quantifiers give both same- and opposite-polarity inclusions at the next
level, and negation exchanges Σ⁰ and Π⁰ at the same level.

`Soundness.Provable` is inhabitation of the native empty-context derivation
type. `StandardSound.omegaConsistent` uses numeral substitution in the standard
model, and `OmegaConsistent.consistent` uses explosion in the calculus. In the
reverse direction, `OmegaConsistent.sigma1Sound` uses a unary existential whose
body admits numeral refutations, a derivation from the original sentence to
that existential, and standard truth transfer back to the original sentence.
`q_bounded_numeralRefutable` proves the refutation condition for all compiled
bounded bodies by finite numeral case analysis in Q. `ExtendsQ` transports these
refutations to extensions such as PA, and `OmegaConsistent.true_bounded_ex`
applies directly to the single-binder bounded fragment.
`OmegaConsistent.sigma1Sound_of_extendsQ` still assumes
`BoundedSigma1Normalizes` for arbitrary finite existential blocks. Standard
semantic saturation alone supplies no derivation for this step. The standard
soundness results for Q and PA independently imply their Σ⁰₁ soundness.

## Standard-model institutions

The graph follows the existing Presburger institution through native scoped
arithmetic to closed second-order arithmetic. The Presburger node uses the
repository's unsorted first-order syntax with equality (`UFOL`), whose general
institution is listed as related to CASL. The arithmetic and second-order nodes
are Silmaril registrations with one fixed signature each. They use the Hets
formalization of `LogicGraph` and `DevGraph`. The pinned upstream Hets registry
has no entries for these new institutions or comorphisms.

`additive_entails_iff` borrows entailment along both edges. Model expansion here
means that the single designated source model is the reduct of the designated
target model. In the heterogeneous development graph, the global link imports a
list of native arithmetic assumptions into full SOA. The full standard model is
a model of that node exactly when ℕ satisfies the list, and a PA derivation under
those assumptions gives a local semantic implication at the SOA node. The
proof-producing PA compiler itself takes empty-context derivations.

`prenexSound_of_soa` gives standard realization for translated presentations at
every finite Σ⁰ and Π⁰ level. These levels are assigned using the source
presentations. For ω-consistency, the compiler names the existential binder and
checked numeral substitution yields the translated instance. Source negation
compiles to implication into the compiler's contradiction. Full SOA soundness
proves ω-consistency for these translated unary formulas and proof preservation
pulls that result back to PA. The reverse transport is checked for the proof
image with PA provenance, where injectivity of the sentence compiler recovers a
source proof. Reflection of arbitrary full SOA proofs into PA would require a
separate result.

## Set theory

The ZF presentation uses finite variable indices and capture-avoiding
substitution. Its nine primitive set-theoretic schemas match the selected
set.mm ZF0 assertion shapes, including the replacement schema's shadowing
binder. ZFC extends the same calculus with choice. `ZF.sound` works in any
nonempty membership structure satisfying the stated schemas;
`ZFC.zfSet_sound` uses Mathlib's `ZFSet` universe. The consistency statements are
external results in Lean using that model. They are relative to Lean and its
standard axioms, rather than self-consistency theorems inside ZF or ZFC.

The Metamath bridge proves bidirectional provability for the common named
language with the nine ZF schemas, choice and four propositional assertions.
It constructs finite, well-formed native frames with checked sorting and
disjoint-variable conditions. The independent and native proof objects retain
their own syntax and derivation constructors. `ZF.emptySetProof`,
`ZFC.choiceAndEmptyProof` and the reflected extensionality application in
`Inductive.Tests` exercise both the object logic and the bridge.

## Further translations

| Current result | Concrete next step |
| --- | --- |
| `WKL0Sep` implements Σ⁰₁ separation. | Define the binary-tree form of weak König's lemma and prove equivalence over RCA₀ before exposing the name WKL₀ without qualification. |
| The two full second-order presentations have equal provability. | Preserve the theorem as an equivalence of inhabited proof types; a category isomorphism would also need inverse maps on individual proof fibers. |
| Independent/native SOA correspondence covers the Hilbert fragment, with exact syntax identities for the remaining schemas. | Build sorting and disjoint-variable certificates for induction/comprehension instances, translate number/set generalization, and prove reverse classification of all native schema applications. |
| The independent SOA proof interpreter is sound under the explicit `ValidAxioms` condition; the propositional Hilbert fragment is valid in every Henkin structure. | Prove each subsystem's axiom schemas valid under explicit model closure conditions, then instantiate the all-rule soundness theorem. The concrete standard environment and identity proof exercise the unconditional fragment. |
| ZF/ZFC correspondence covers the named common schema/propositional fragment. | Translate native predicate/equality rules; for larger class terms, prove definition elimination, sort preservation, binder freshness, translated defining axioms and derivation reflection. |
| Q and PA soundness use the standard ℕ model. | Generalize evaluation to arbitrary arithmetic structures and parameterize axiom soundness by the structure's Q/PA axioms. |

The selected set.mm assertions and their exact source hashes are recorded in
[data/metamath](../../data/metamath/README.md). Mathlib is pinned by the root Lake
manifest. Simpson's *Subsystems of Second Order Arithmetic* is a background
reference for the conventional subsystem names; see
[references.bib](../../references.bib).
