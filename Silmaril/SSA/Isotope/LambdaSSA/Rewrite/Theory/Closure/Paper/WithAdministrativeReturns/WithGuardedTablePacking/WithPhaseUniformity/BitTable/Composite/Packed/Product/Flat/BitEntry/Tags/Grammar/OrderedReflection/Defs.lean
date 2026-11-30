module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # Termination access and common reachable tables for the latest-reply grammar -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

variable {K L : Nat}

/-- Some finite sequence of reply tags leads from this row to an outward arm.
The Bit request model permits both tags and both payloads at every request. -/
inductive ExitAccess (d : NTable K) : Fin (K + 1) → Prop
  | exit {i tag} : d.branch i tag = .exit → ExitAccess d i
  | jump {i j tag} : d.branch i tag = .goto j → ExitAccess d j → ExitAccess d i

/-- A literal table with only reachable rows and two row simulations,
whose images are exactly the rows reachable from the respective entries. -/
structure CommonReachable (d : NTable K) (e : NTable L) where
  size : Nat
  table : NTable size
  left : Fin (size + 1) → Fin (K + 1)
  right : Fin (size + 1) → Fin (L + 1)
  left_simulation : RowSimulation table d left
  right_simulation : RowSimulation table e right
  reachable : ∀ p, table.Reachable p
  left_image : ∀ i, (∃ p, left p = i) ↔ d.Reachable i
  right_image : ∀ i, (∃ p, right p = i) ↔ e.Reachable i

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
