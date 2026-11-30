module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Trim.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Trim

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline.Trim

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N m : Nat}

theorem lift_map {rows : Fin (N+1) → FlatRow N m} {a : ResidualAction N m} (h : Target rows a) :
    (lift rows a).map (place rows) = a :=
  lift_map_proof h

theorem reply_map (rows : Fin (N+1) → FlatRow N m) (i : Fin (active rows).length)
    {op q : Bool} {next : Bool → Bool → ResidualAction N m}
    (row : rows (place rows i.succ) = .request op q next) (tag pl : Bool)
    (target : Target rows (next tag pl)) :
    ((table rows).reply i tag pl).map (place rows) = next tag pl := by
  change rows ((active rows).get i) = .request op q next at row
  simpa only [table, row, fields] using lift_map target

theorem row_map (rows : Fin (N+1) → FlatRow N m)
    (spin : rows 0 = .terminal (.jump 0))
    (closed : ∀ j op q k, rows j = .request op q k → ∀ tag pl, Target rows (k tag pl))
    (i : Fin ((active rows).length+1)) :
    mapPlan (mapTransfer (place rows)) ((table rows).row i) = (rows (place rows i)).plan :=
  row_map_proof rows spin closed i

/-- The compact readback has the exact flat literal CFG as its replay endpoint. -/
theorem replay (rows : Fin (N+1) → FlatRow N m) (a : Bool → ResidualAction N m)
    (spin : rows 0 = .terminal (.jump 0)) (entry : ∀ b, Target rows (a b))
    (closed : ∀ j op q k, rows j = .request op q k → ∀ tag pl, Target rows (k tag pl)) :
    WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG (fun j => (rows j).plan) a)
      ((table rows).enter (fun b => lift rows (a b))) (Bits m) :=
  (selected_map_replay (place rows) (table rows).row (fun j => (rows j).plan)
    (row_map rows spin closed) (fun b => lift rows (a b)) a (fun b => lift_map (entry b))).symm

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline.Trim
