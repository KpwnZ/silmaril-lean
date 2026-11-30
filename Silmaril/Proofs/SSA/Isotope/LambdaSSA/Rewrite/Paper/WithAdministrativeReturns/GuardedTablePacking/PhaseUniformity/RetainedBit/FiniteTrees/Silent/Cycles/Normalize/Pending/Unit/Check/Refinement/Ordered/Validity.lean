module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Simulation
import Silmaril.Semantics.NondeterministicTrace.Approximation.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered

open Silmaril.Elgot.OrderedKleisli
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)

variable {N M m : Nat} {g : UnitTable N m} {h : UnitTable M m}
  {a : Bool → ResidualAction N m} {b : Bool → ResidualAction M m}

theorem accepted_valid_proof (ok : included g h a b = true) : ValidInBottomModels g h a b := by
  intro F monad lawful iteration elgot order bot mono least request q
  obtain ⟨R,roots,steps⟩ := accepted_simulation ok
  exact simulation_limit_proof request g h mono least steps (roots q)

theorem valid_accepted_proof (valid : ValidInBottomModels g h a b) : included g h a b = true := by
  let _ := Tagged.outcomeOrder Word RequestTag
  let _ := Tagged.outcomeBot Word RequestTag
  apply included_eq_true_iff.2
  intro q
  have le := valid Trace Tagged.outcome_bind_monotone Tagged.outcome_bottom_iteration Pending.request q
  rw [UnitTable.enter, UnitTable.enter, selected_observe, selected_observe]
  exact le

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered
