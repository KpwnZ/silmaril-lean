module

import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``Machine.Path.append,
    ``Machine.Path.map,
    ``Machine.Path.visible_append,
    ``Machine.Path.visible_map,
    ``Machine.WeakSimulation.matchRun,
    ``Machine.WeakSimulation.observationsLE,
    ``Machine.WeakSimulation.refl,
    ``Machine.WeakSimulation.trans]
  for decl in declarations do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
