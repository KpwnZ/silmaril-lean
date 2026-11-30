module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Unit.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Compile

theorem compile_map_replay_proof (f : Bool → Bool) {K m : Nat} (t : Table K m) (i : Fin (K+1)) :
    Unit.Replays (Outline.compile (mapTable f t) i) (Unit.mapPresentation f (Outline.compile t i)) := by
  apply Unit.replay_of_tagged_eq
  intro q
  exact (compile_evaluate taggedModel.interpretation (mapTable f t) i q).symm.trans
    ((evaluate_map f taggedModel t i q).trans
      ((compile_evaluate (taggedModel.reduct f).interpretation t i q).trans
        (Unit.evaluate_map f taggedModel (Outline.compile t i) q).symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Compile
