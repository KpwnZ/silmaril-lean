module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

/-! # A two-header cycle with an unreachable effectful prefix -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

abbrev UnitExits : LCtx (Ty Empty) := [Ty.unit, Ty.unit]

def nextRow (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The two live rows alternate on a left reply. Each request consumes the
carried Bit. A right reply selects an outward position by its payload. -/
def small : NTable 1 where
  label i := decide (i = 1)
  branch i tag := if tag then .exit else .goto (nextRow i)
  start := 0

/-- The extra first row issues its own visible request and loops to itself.
Neither the entry nor either live row targets it. -/
def large : NTable 2 where
  label i := decide (i ≠ 1)
  branch i tag :=
    if i = 0 then .goto 0 else if tag then .exit else .goto (if i = 1 then 2 else 1)
  start := 1

/-- The final payload is consumed as a tag for the two ordered Unit exits. -/
def exitRoute : Region signature.Instr := .case (.var 0) (.br 0 .unit) (.br 1 .unit)

theorem exitRoute_typed : ValueBranches [Bit, Bit] exitRoute UnitExits :=
  .case (A := Ty.unit) (B := Ty.unit) (.var (i := 0) rfl)
    (.br (ℓ := 0) rfl .unit) (.br (ℓ := 1) rfl .unit)

def pruned : Region signature.Instr := small.withExit exitRoute
def original : Region signature.Instr := large.withExit exitRoute

/-- Repeat from row zero to one with true, then back to zero with false.
The final payload selects either outward position. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event false false (false, true)) *
    (FreeMonoid.of (event true true (false, false)) * FreeMonoid.of (event false false (true, out)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail.Example
