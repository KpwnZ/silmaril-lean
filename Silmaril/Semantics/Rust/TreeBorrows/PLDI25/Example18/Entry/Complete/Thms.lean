module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Example.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

/-- A checked entry preserves an old public store on a disjoint allocated block. -/
theorem public_store_after_entry {view : HeapletView} {owners : CallMap}
    {t s atFT atFS : Sparse.State} {block : Block} {loc : Location} {newTag : Tag}
    {p : Sparse.Place} (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (fresh : Allocation.FreshBlock s.heap block)
    (target : Outside loc.1 block (initCall t) atFT)
    (source : Outside loc.1 block (initCall s) atFS)
    (outside : p.location.1 ≠ loc.1)
    (store : Callee.PublicStore view owners loc t s p) :
    Callee.PublicStore (Allocation.localView view (Allocation.cell s block).location)
      (ownCall (ownCall owners s.nextCall []) s.nextCall [(newTag, loc)]) loc atFT atFS p :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.public_store_after_entry
    wfT wfS fresh target source outside store

/-- Chain the twelve literal entry steps, the admitted calls with paired
activation, and the literal post-g load into the universally matched
cleanup and call-exit suffix. The entry and call runs are for the selected
thread and use the write policy on old public allocations. -/
theorem run_example18 {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (sourceF : ∃ fn, programS "f" = some fn) (sourceG : ∃ fn, programS "g" = some fn)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ block atFT atFS afterGT afterGS,
      let call := s.nextCall
      let p := Allocation.cell s block
      let value := Sparse.Scalar.pointer loc old
      let via := s.nextTag + 1
      let tag := [old, via]
      let owner := ownCall (ownCall owners call []) call [(tag, loc)]
      let localView := Allocation.localView view p.location
      Source.Steps (Allocation.Head programT) 12 (Allocation.entryExpr value argFT argGT true)
        t (beforeF p call argFT argGT true) atFT ∧
      Source.Steps (Allocation.Head programS) 12 (Allocation.entryExpr value argFS argGS false)
        s (beforeF p call argFS argGS false) atFS ∧
      OpenCall.FramedState scalarRel localView owner call tag p.location loc (.reserved false) atFT atFS ∧
      OpenCall.ContinuationRun (Activation.Step programT) (Activation.Step programS)
        (.inl (beforeF p call argFT argGT true)) (.inl (beforeF p call argFS argGS false))
        (asThread (OpenCall.afterG p call true)) (asThread (OpenCall.afterG p call false))
        atFT atFS afterGT afterGS ∧
      Concurrent.LocalSteps AfterGStep 0 (asThread (OpenCall.afterG p call true)) afterGT
        (.inl (freeThenExit p.location p.tag call)) afterGT ∧
      Concurrent.LocalSteps AfterGStep 2 (asThread (OpenCall.afterG p call false)) afterGS
        (.inl (writeThenFree loc via p.location p.tag call)) afterGS ∧
      SuffixRefines
        (fun target source =>
          StateRel scalarRel (((Activation.activeView localView tag loc).free p.location).publish tag)
            ((owner.emptyPayload call).erase call) target source ∧
          PublicAt scalarRel target.heap source.heap loc)
        [3, 1, 1, 1] (.inl (freeThenExit p.location p.tag call)) afterGT
        (.inl (writeThenFree loc via p.location p.tag call)) afterGS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.run_example18
    related wfT wfS rootT rootS publicByte bounds tables argsF argsG sourceF sourceG writes otherBlocks zeroRel

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
