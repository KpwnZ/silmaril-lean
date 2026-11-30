module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # Ordered and mutually dependent pair fibers -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.MergeSchedule.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open ClosedTail.Example (exitRoute)

/-- Row 0 chooses between rows 1 and 2. Their repeat arms lead to distinct
copies 3 and 4. Both copies can return to row 0. -/
def original : NTable 4 where
  label i := decide (i.val < 3)
  branch i tag :=
    if i = 0 then .goto (if tag then 2 else 1)
    else if tag then .exit
    else if i = 1 then .goto 3
    else if i = 2 then .goto 4
    else .goto 0
  start := 0

/-- Three written rows: the entry, the class of 1 and 2, and the class of
3 and 4. The latter class uses a different opcode. -/
def compact : NTable 2 where
  label i := decide (i.val < 2)
  branch i tag :=
    if i = 0 then .goto 1
    else if tag then .exit
    else if i = 1 then .goto 2
    else .goto 0
  start := 0

def firstLayout : MergeLayout 3 := ⟨Equiv.refl _, Equiv.refl _⟩
def secondLayout : MergeLayout 2 := ⟨Equiv.swap 1 3, Equiv.swap 1 2⟩

def finalMap : Fin 5 → Fin 3 := secondLayout.rowMap ∘ (firstLayout.rowMap ∘ id)

def before : Region signature.Instr := original.withExit exitRoute
def after : Region signature.Instr := compact.withExit exitRoute

/-- Visits rows 0, 1, 3, 0, 2, 4 and forwards a changed Bit at each repeat. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event true false (false, true)) *
    (FreeMonoid.of (event true true (false, false)) *
      (FreeMonoid.of (event false false (false, true)) *
        (FreeMonoid.of (event true true (true, false)) *
          (FreeMonoid.of (event true false (false, true)) *
            FreeMonoid.of (event false true (true, out))))))

/-- Both fibers of a four-row cycle have two rows. Each repeat enters the
other fiber at a destination that depends on its source row. -/
def dependentCycle : NTable 3 where
  label i := decide (i = 1 ∨ i = 3)
  branch i tag :=
    if tag then .exit
    else .goto (if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0)
  start := 0

def mutualTarget : NTable 1 where
  label i := decide (i = 1)
  branch i tag := if tag then .exit else .goto (if i = 0 then 1 else 0)
  start := 0

def mutualMap (i : Fin 4) : Fin 2 := if i = 1 ∨ i = 3 then 1 else 0

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.MergeSchedule.Example
