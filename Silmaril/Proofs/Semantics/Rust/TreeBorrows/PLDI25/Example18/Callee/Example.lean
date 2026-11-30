module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
open OpenCall (Program ResultRel ScalarRel ContinuationRun PreservesCaller seq callExpr overwrite)

private theorem keep_cell {s s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (domain : ∀ l, (s'.heap l).isSome = (s.heap l).isSome)
    (blocks : s'.blocks = s.blocks) (localCell : LocalCell s loc tag) : LocalCell s' loc tag := by
  refine ⟨?_, ?_⟩
  · intro off
    rw [domain]
    exact localCell.cell off
  · rw [blocks]
    exact localCell.root

private theorem keep_site {view : HeapletView} {owners : CallMap} {loc : Location}
    {call : CallId} {cell : Sparse.Place} {root via : Sparse.NumericTag} {t s t' s' : Sparse.State}
    (site : Activation.Site cell loc root via call t s) (kept : PreservesCaller view owners loc t s t' s') :
    Activation.Site cell loc root via call t' s' :=
  ⟨site.size, ⟨site.cleanup.separate,
    keep_cell kept.targetDomain kept.targetBlocks site.cleanup.targetCell,
    keep_cell kept.sourceDomain kept.sourceBlocks site.cleanup.sourceCell⟩,
    (kept.sourceDomain loc).trans site.allocated,
    by simpa only [Activation.RetagAllocation, kept.targetBlocks] using site.targetTree,
    by simpa only [Activation.RetagAllocation, kept.sourceBlocks] using site.sourceTree⟩

private theorem writes_after_activation {view : HeapletView} {owners : CallMap} {tag : Tag}
    {loc : Location} {via : Sparse.NumericTag} {p : Sparse.Place} {t s : Sparse.State}
    (before : PublicStore view owners loc t s p) (otherBlock : p.location.1 ≠ loc.1) :
    PublicStore (Activation.activeView view tag loc) owners loc
      (Activation.activatedState t loc via 0) (Activation.activatedState s loc via 10) p := by
  refine ⟨before.size, before.outside, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (localCell | ⟨c, tg, payload, active, found, member⟩)
    · exact before.writable (Or.inl localCell)
    · rcases active with ⟨_, here⟩ | old
      · exact before.outside here
      · exact before.writable (Or.inr ⟨c, tg, payload, old, found, member⟩)
  · simpa [Activation.activatedState, overwrite, before.outside] using before.allocatedT
  · simpa [Activation.activatedState, overwrite, before.outside] using before.allocatedS
  · simpa [Activation.activatedState, overwrite, otherBlock] using before.treeT
  · simpa [Activation.activatedState, overwrite, otherBlock] using before.treeS

theorem resume_example18 {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {root via : Sparse.NumericTag} {cell : Sparse.Place} {loc : Location}
    {t s : Sparse.State} {argFT argFS argGT argGS : Source.Result}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (sourceF : ∃ fn, programS "f" = some fn) (sourceG : ∃ fn, programS "g" = some fn)
    (initial : World allowed scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Activation.Site cell loc root via call t s)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ finalT finalS,
      ContinuationRun (Activation.Step programT) (Activation.Step programS)
        (.inl (seq (callExpr "f" argFT) (OpenCall.afterF cell call argGT true)))
        (.inl (seq (callExpr "f" argFS) (OpenCall.afterF cell call argGS false)))
        (asThread (OpenCall.afterG cell call true)) (asThread (OpenCall.afterG cell call false)) t s finalT finalS ∧
      Concurrent.LocalSteps AfterGStep 0 (asThread (OpenCall.afterG cell call true)) finalT
        (.inl (freeThenExit cell.location cell.tag call)) finalT ∧
      Concurrent.LocalSteps AfterGStep 2 (asThread (OpenCall.afterG cell call false)) finalS
        (.inl (writeThenFree loc via cell.location cell.tag call)) finalS ∧
      SuffixRefines
        (fun target source =>
          StateRel scalarRel (((Activation.activeView view [root, via] loc).free cell.location).publish [root, via])
            ((owners.emptyPayload call).erase call) target source ∧ PublicAt scalarRel target.heap source.heap loc)
        [3, 1, 1, 1] (.inl (freeThenExit cell.location cell.tag call)) finalT
        (.inl (writeThenFree loc via cell.location cell.tag call)) finalS := by
  obtain ⟨fT, fS, _, _, runsF, _, worldF, keptF⟩ := complete_call
    (restT := OpenCall.afterF cell call argGT true) (restS := OpenCall.afterF cell call argGS false)
    tables argsF sourceF initial
  obtain ⟨stepT, stepS, active, owned, cleanup, zero⟩ := Activation.activate_after_f
    (programT := programT) (programS := programS) argGT argGS worldF.framed (keep_site site keptF)
  have worldG : World allowed scalarRel (Activation.activeView view [root, via] loc) owners call
      [root, via] cell.location loc .active (Activation.activatedState fT loc via 0)
      (Activation.activatedState fS loc via 10) :=
    ⟨active, fun p hp => writes_after_activation (worldF.writes p hp) (otherBlocks p hp)⟩
  obtain ⟨finalT, finalS, _, _, runsG, _, finalWorld, keptG⟩ := complete_call
    (restT := OpenCall.afterG cell call true) (restS := OpenCall.afterG cell call false)
    tables argsG sourceG worldG
  have runsA : ContinuationRun (Activation.Step programT) (Activation.Step programS)
      (asThread (OpenCall.afterF cell call argGT true)) (asThread (OpenCall.afterF cell call argGS false))
      (.inl (seq (callExpr "g" argGT) (OpenCall.afterG cell call true)))
      (.inl (seq (callExpr "g" argGS) (OpenCall.afterG cell call false))) fT fS
      (Activation.activatedState fT loc via 0) (Activation.activatedState fS loc via 10) :=
    ⟨⟨4, by decide, stepT⟩, ⟨4, by decide, stepS⟩⟩
  obtain ⟨postOwned, postCleanup, postZero⟩ :=
    OpenCall.preserve_store_premises keptG owned cleanup zero
  obtain ⟨targetAt, sourceLoad, numeric⟩ := after_g_to_suffix finalWorld.framed postCleanup site.size
  exact ⟨finalT, finalS, OpenCall.continuation_run_append (OpenCall.continuation_run_append runsF runsA) runsG,
    targetAt, sourceLoad, post_g_suffix finalWorld.framed.related finalWorld.framed.wf
      (OpenCall.frame_activated finalWorld.framed.frame) postOwned numeric postCleanup postZero zeroRel⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
