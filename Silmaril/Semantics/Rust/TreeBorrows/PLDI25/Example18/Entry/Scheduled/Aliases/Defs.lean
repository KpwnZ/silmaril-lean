module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

open PhaseScheduler (Active Model runtimePool entryT entryS)

/-- A checked one-slot run through entry, a finite related call to f, and
activation. The endpoint is the call to g with the existing Active phase facts. -/
structure AliasedActivationRun (m : Model) (t s atFT atFS afterFT afterFS activeT activeS : Sparse.State) : Prop where
  targetEntry : Prefix m.targetProgram 12 (initial t m.loc m.root m.argFT m.argGT true) (entryT m atFT)
  sourceEntry : Prefix m.sourceProgram 12 (initial s m.loc m.root m.argFS m.argGS false) (entryS m atFS)
  targetReplay : RetagReplay t atFT m.loc m.root m.via m.call
  sourceReplay : RetagReplay s atFS m.loc m.root m.via m.call
  targetCousins : Activation.CousinAllocation afterFT m.loc m.root m.via m.call
  sourceCousins : Activation.CousinAllocation afterFS m.loc m.root m.via m.call
  beforeActivation : OpenCall.FramedState m.scalarRel m.view m.owners m.call m.tag
    m.cell.location m.loc (.reserved false) afterFT afterFS
  targetWFAfterF : Source.StateWF afterFT
  cleanupAfterF : LocalCleanup afterFT afterFS m.loc m.cell.location m.cell.tag
  returnedF :
    ∃ rt rs, m.resultRel rt rs ∧
      OpenCall.ContinuationRun (Activation.Step m.targetProgram) (Activation.Step m.sourceProgram)
        (entryT m atFT).1 (entryS m atFS).1 (asThread m.restFT) (asThread m.restFS) atFT atFS afterFT afterFS
  sourceSafeAfterF : Concurrent.PoolSafe (Activation.Step m.sourceProgram)
    (runtimePool (asThread m.restFS, afterFS))
  sourceSafeBeforeG : Concurrent.PoolSafe (Activation.Step m.sourceProgram)
    (runtimePool (.inl m.atGS, activeS))
  targetRun : ∃ n, Concurrent.PoolSteps (Step m.targetProgram)
    (runtimePool (initial t m.loc m.root m.argFT m.argGT true)) (List.replicate n 0)
    (runtimePool (.inl m.atGT, activeT))
  sourceRun : ∃ n, Concurrent.PoolSteps (Step m.sourceProgram)
    (runtimePool (initial s m.loc m.root m.argFS m.argGS false)) (List.replicate n 0)
    (runtimePool (.inl m.atGS, activeS))
  active : Active m activeT activeS
  targetWF : Source.StateWF activeT
  oldCousin :
    ∃ root cousin aliases,
      s.blocks m.loc.1 = some (root :: cousin :: aliases) ∧
      accessRelation cousin.info.path m.tag = .cousin ∧
      activeS.blocks m.loc.1 = some
        ((root :: reservedChild [m.root] m.via m.call m.loc.2 :: cousin :: aliases).map
          (Activation.activateCousinItem m.root m.via m.loc.2))

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
