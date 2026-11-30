module

import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``Machine.WeakSimulation.parallel,
    ``Machine.WeakSimulation.bind,
    ``Machine.WeakSimulation.indexed,
    ``Machine.WeakSimulation.feedback,
    ``Machine.WeakSimulation.iterateMachines]
  for decl in declarations do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
