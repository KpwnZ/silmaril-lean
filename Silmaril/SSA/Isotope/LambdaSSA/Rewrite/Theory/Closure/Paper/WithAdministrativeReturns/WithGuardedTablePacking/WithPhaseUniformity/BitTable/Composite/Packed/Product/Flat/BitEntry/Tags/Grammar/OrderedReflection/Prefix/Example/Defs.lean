module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection.PrefixExample

open ClosedTail.Example (exitRoute)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)

/-- The first request can return or enter row one. The latter performs
visible requests forever, forwarding each reply payload to itself. -/
def table (loopOpcode : Bool) : NTable 1 where
  start := 0
  label i := if i = 0 then false else loopOpcode
  branch i tag := if i = 0 ∧ tag = true then .exit else .goto 1

def written (loopOpcode : Bool) : Region signature.Instr := (table loopOpcode).withExit exitRoute

/-- Enter with a `true` payload, take the self-edge with a `false`
payload, and observe the next request pending. -/
def loopWord (q : Bool) : Word :=
  FreeMonoid.of (event false q (false, true)) *
    (FreeMonoid.of (event false true (true, false)) * 1)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection.PrefixExample
