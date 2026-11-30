module

public import Silmaril.Automata.CA.Life.Universality.Defs
import Silmaril.Proofs.Automata.CA.Life.Universality.Bridge
import Silmaril.Proofs.Automata.CA.Life.Universality.Main

public section
namespace Silmaril.Automata.CA.Life

/-- Sparse enumeration of a population represents the same configuration at every site. -/
theorem populationPattern_toConfig (cells : Finset Cell) :
    (populationPattern cells).toConfig = populationConfig cells :=
  UniversalityProofs.populationPattern_toConfig cells

/-- One fixed finite Life layout implements the universal partial-recursive evaluator. The
window encoder is computable, the halt signal gives exactly the domain of the evaluator, and
the output is correct at every sufficiently late generation of each halting run. -/
theorem exists_universal_layout :
    ∃ layout : UniversalLayout,
      (∃ encode : Nat.Partrec.Code → Nat → Window, Computable₂ encode ∧
        ∀ code input, (encode code input).cells = layout.seed code input) ∧
      (∀ code input, (code.eval input).Dom ↔ layout.haltSignal code input) ∧
      (∀ code input, ∀ value ∈ code.eval input, ∃ T, ∀ t ≥ T,
        layout.readOutput (((populationPattern (layout.seed code input)).evolve rule t).toFinset) =
          value) :=
  UniversalityProofs.exists_universal_layout

end Silmaril.Automata.CA.Life
