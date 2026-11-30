# Typed RVSDG import equations

This experimental layer specializes the [acyclic RVSDG dialect institution](rvsdg-institution.md)
to named primitive imports. It is the first shared infrastructure increment for
the Rust formalization.

`Imports.Signature` assigns each name an ordered input and output `Profile`
over fixed value and state sorts. A `Signature.Hom` maps names and preserves
their profiles exactly. Such maps compose, so a rename followed by the
inclusion into a larger import table is a single signature morphism.
`Signature.toRVSDG` turns each declared name into an opcode at its profile.
[Definitions](../../../../Silmaril/SSA/RVSDG/Institution/Imports/Defs.lean)

`Imports.Equation` uses the existing equations between numbered graphs with
the same input and output ports. Models give total deterministic
interpretations of the imports over value and state carriers. Satisfaction
compares the full returned tuple at every input, including any returned state.
`Equation.map` relabels import nodes. `reduct` keeps the target carriers and
interprets each source name by its image. `Equation.satisfaction` transports
satisfaction in both directions using the existing RVSDG theorem. `Imports.inst`
uses the existing room functor, with the signature functor supplying the
identity and composition laws for import maps.
[Theorems](../../../../Silmaril/SSA/RVSDG/Institution/Imports/Thms.lean)

The checked example renames two state imports and extends the signature with an
import that reads state into a value port. The equation compares two successive
unit advances with a single double advance. It holds when the latter adds two
and fails at initial state zero when it adds three.
[Example](../../../../Silmaril/SSA/RVSDG/Institution/Imports/Examples.lean)

For finite-script lowering, `Signature.call` builds a typed opcode,
`Signature.bind` wires it into an RVSDG term, and `Term.toGraph` collects the
numbered graph. `Model.ofImports` takes a callback at each named profile.
State can travel on state ports and faults can be represented by explicit
results. The planned script lowering supplies the wiring and control flow for
fault propagation. This layer covers deterministic acyclic graph equations.

```sh
lake build --wfail +Silmaril.SSA.RVSDG.Institution.Imports.Examples
scripts/check-layout.sh
```
