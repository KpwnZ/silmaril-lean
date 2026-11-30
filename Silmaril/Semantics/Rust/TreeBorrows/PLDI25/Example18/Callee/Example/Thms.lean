module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Example

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open OpenCall (Program ResultRel ScalarRel ContinuationRun seq callExpr)

/-- Execute a selected slot through the two admitted calls and the checked
paired activation, then apply the existing post-g load and suffix proofs.
Disjoint public allocations keep the write policy valid across activation. -/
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
        (.inl (writeThenFree loc via cell.location cell.tag call)) finalS :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.resume_example18
    tables argsF argsG sourceF sourceG initial site otherBlocks zeroRel

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
