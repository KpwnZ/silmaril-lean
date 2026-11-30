module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Trim.Defs

/-! # Executable comparison of written retained-Bit CFGs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Source

variable {K L m : Nat}

/-- Compare both actual public Bit inputs of the written tables. -/
def compare (t : Table K m) (u : Table L m) : Bool :=
  let l := Outline.compile t t.start
  let r := Outline.compile u u.start
  Check.compare l.table r.table l.select r.select

/-- Find an original input and finite observation on exactly one side. -/
def counterexample (t : Table K m) (u : Table L m) : Option (Witness m) :=
  let l := Outline.compile t t.start
  let r := Outline.compile u u.start
  Check.counterexample l.table r.table l.select r.select

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Source
