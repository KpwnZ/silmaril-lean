module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Defs

/-! # Native weak-tree execution of written retained-Bit CFGs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source

/-- Run the literal written region at the selected original header and actual
input Bit. The public entry uses the table's stored start header. -/
noncomputable def runAt {K m : Nat} (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    Silmaril.Elgot.ITree.Tree Events TwoExitPoll.Result :=
  runLiteral (t.enter i) q

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source
