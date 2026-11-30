module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Certificates

/-! # Executable normalization of silent orbits -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

/-- Mark the states whose bounded orbit scan reaches a repeated state. -/
def Table.computedClosed (t : Table K m) : Closed t :=
  ⟨fun s => (t.classifySilent s).spins, by exact computed_closed_proof t⟩

/-- Rank finite forwarding paths by the number of hops computed by the scan.
Position zero remains the canonical spin. -/
def Table.computedHops (t : Table K m) : RankedHops t.computedClosed.row :=
  ⟨rfl, distanceRank (fun s => (t.classifySilent s).distance),
    by
      exact t.computedClosed.distance_rank_falls (computed_marks_proof t)
        (fun s => (t.classifySilent s).distance) (computed_distance_falls_proof t)⟩

/-- The action at an original residual, using the scanner's target directly. -/
def Table.computedAction (t : Table K m) (s : State K) : ResidualAction (count K) m :=
  (t.classifySilent s).target

/-- Redirect a leaf to an exact ordered result, a request root, or spin. -/
def Table.computedRedirect (t : Table K m) : Transfer K m → Transfer (count K) m
  | .exit e b => .exit e b
  | .jump j b => match t.computedAction (j,b) with
    | .exit e b => .exit e b
    | .jump k => .jump k false

/-- Keep the original residual positions, with spin at zero.
All leaves use the computed targets, including leaves in unreachable slots. -/
def Table.computedRows (t : Table K m) : Fin (count K+1) → Plan (count K) m :=
  Fin.cases (spinPlan _ _) (fun j => mapPlan t.computedRedirect (t.plan (residualState j)))

/-- The normalized mixed Unit-plan CFG with the same ordered outward labels. -/
def Table.computedNormalized (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  selectedUnitCFG t.computedRows (fun b => t.computedAction (i,b))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
