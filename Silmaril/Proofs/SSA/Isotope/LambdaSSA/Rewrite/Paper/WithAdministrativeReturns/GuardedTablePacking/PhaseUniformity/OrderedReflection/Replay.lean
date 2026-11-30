module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open ClosedTail.Example (UnitExits exitRoute exitRoute_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L : Nat} {d : NTable K} {e : NTable L}

private theorem replay_simulation {f : Fin (K + 1) → Fin (L + 1)} (sim : RowSimulation d e f) :
    WithPhaseUniformity.Eqv false [Bit] d.source e.source [Bit] := by
  apply (d.eqv_iff_bisimulation e).2
  refine ⟨fun i j => f i = j, ?_, ?_, sim.start⟩
  · rintro i _ rfl
    exact sim.label i
  · rintro i _ rfl tag pl
    have arm := sim.branch i tag
    cases tag
    · change Act.Rel _ ((d.branch i false).toAct pl) ((e.branch (f i) false).toAct pl)
      rw [← arm]
      cases d.branch i false <;> exact (by simp [Act.Rel, NLeaf.rename, NLeaf.toAct])
    · change Act.Rel _ ((d.branch i true).toAct pl) ((e.branch (f i) true).toAct pl)
      rw [← arm]
      cases d.branch i true <;> exact (by simp [Act.Rel, NLeaf.rename, NLeaf.toAct])

theorem replay_of_common_proof (common : CommonReachable d e) :
    WithPhaseUniformity.Eqv false [Bit] (d.withExit exitRoute) (e.withExit exitRoute) UnitExits :=
  .lsubstPost ((replay_simulation common.left_simulation).symm.trans (replay_simulation common.right_simulation))
    d.source_typed e.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ exitRoute_typed.hasType)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
