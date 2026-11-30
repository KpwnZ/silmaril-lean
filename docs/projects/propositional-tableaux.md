# Checked propositional tableaux

`Silmaril.Logic.Tableau.Propositional.Defs` defines signed formulas over the
classical propositional institution's `PL.Formula` and branches with a list of
pending assertions and a list of SAT `Literal`s. `Branch.next` processes the
head of the pending list. It closes on true falsity, moves atoms to the literal
list, and gives one or two children for the connective rules. Once the pending
list is empty, closure requires a complementary pair of literals.

`Certificate.check` replays a caller-supplied tree against a caller-supplied
branch. A leaf claims closure, a unary node supplies one child, and a split
supplies both children in rule order. `Propositional.Thms` proves that each step
preserves the satisfying valuations (`Branch.next_iff`) and that every accepted
certificate refutes its branch (`Certificate.check_sound`).

`Branch.ofEntailment Γ φ` asserts the finite premises `Γ` true and the
conclusion `φ` false. `Certificate.check_entails` turns acceptance into
`(PL.room P).Entails {ψ | ψ ∈ Γ} φ`. The empty premise list checks validity by
refuting the false assertion of `φ`.

For first-order tableaux, the existing institution's term interpretation and
substitution lemmas would justify instantiating true universals and false
existentials. Such rules may retain the quantified assertion for later
instances. True existentials and false universals require a fresh eigenconstant
of the appropriate sort and a proof that a satisfying model can be expanded
with a witness and then reduced along the signature extension. A first-order
checker would verify these side conditions at replay time. The propositional
termination measure and completeness theorem apply to the connective rules
above.

```sh
lake build --wfail +Silmaril.Logic.Tableau.Propositional.Tests
```
