module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

/-- Execute one admitted paired head effect and preserve the caller's
operational and ownership frame and retained heaplets. -/
theorem public_head_match {targetProgram sourceProgram : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {pointerCell loc : Location} {phase : Permission}
    {t s t' s' : Sparse.State} {et es et' es' : Source.Expr}
    (step : PublicHead targetProgram sourceProgram scalarRel view owners loc et t et' t' es s es' s')
    (framed : FramedState scalarRel view owners call tag pointerCell loc phase t s) :
    Head targetProgram et t et' t' [] ∧ Head sourceProgram es s es' s' [] ∧
      FramedState scalarRel view owners call tag pointerCell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.public_head_match step framed

/-- Recover the runtime premise of the cleanup theorem from the Active frame. -/
theorem frame_activated {view : HeapletView} {owners : CallMap} {call : CallId}
    {tag : Tag} {pointerCell loc : Location} {t s : Sparse.State}
    (frame : Frame view owners call tag pointerCell loc .active t s) :
    ActivatedRetag s call tag loc :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.frame_activated frame

/-- Resolve the two table entries, run the admitted bodies under the caller's
anonymous lets, and resume both continuations. The proof derives the successor
state relation, source well-formedness, logical payload, runtime footprint,
and private heap values from the admitted head effects. -/
theorem resume_call {targetProgram sourceProgram : Program} {scalarRel : ScalarRel}
    {resultRel : ResultRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {pointerCell loc : Location} {phase : Permission}
    {t s finalT finalS : Sparse.State} {name : String} {argT argS rt rs : Source.Result}
    {fnT fnS : Function} {restT restS : Source.Expr}
    (lookupT : targetProgram name = some fnT) (lookupS : sourceProgram name = some fnS)
    (body : PublicRun targetProgram sourceProgram scalarRel resultRel view owners loc
      (fnT.apply argT) t (fnS.apply argS) s rt finalT rs finalS)
    (framed : FramedState scalarRel view owners call tag pointerCell loc phase t s) :
    ContinuationRun (leaf targetProgram) (leaf sourceProgram)
      (.inl (seq (callExpr name argT) restT)) (.inl (seq (callExpr name argS) restS))
      (asThread restT) (asThread restS) t s finalT finalS ∧
    resultRel rt rs ∧ FramedState scalarRel view owners call tag pointerCell loc phase finalT finalS ∧
    PreservesCaller view owners loc t s finalT finalS :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.resume_call lookupT lookupS body framed

/-- Compose the two frozen call continuations through the paired activation
segment. The activation premise supplies the local match for the two writes
of 0 and 10 and converts the Reserved frame to Active. The final prefixes
reach the pending source-only store and target cleanup. -/
theorem resume_f_then_g {programT programS : Program} {stepT stepS : LeafStep} {scalarRel : ScalarRel}
    {resultRel : ResultRel} {reservedView activeView : HeapletView}
    {owners : CallMap} {call : CallId} {tag : Tag} {pointerCell : Sparse.Place} {loc : Location}
    {t s fT fS gT gS finalT finalS : Sparse.State}
    {argFT argFS argGT argGS retFT retFS retGT retGS : Source.Result} {fnFT fnFS fnGT fnGS : Function}
    (includesT : Includes stepT programT) (includesS : Includes stepS programS)
    (lookupFT : programT "f" = some fnFT) (lookupFS : programS "f" = some fnFS)
    (lookupGT : programT "g" = some fnGT) (lookupGS : programS "g" = some fnGS)
    (fBody : PublicRun programT programS scalarRel resultRel reservedView owners loc
      (fnFT.apply argFT) t (fnFS.apply argFS) s retFT fT retFS fS)
    (activation : FramedState scalarRel reservedView owners call tag pointerCell.location loc
        (.reserved false) fT fS →
      ContinuationRun stepT stepS (asThread (afterF pointerCell call argGT true))
        (asThread (afterF pointerCell call argGS false))
        (.inl (seq (callExpr "g" argGT) (afterG pointerCell call true)))
        (.inl (seq (callExpr "g" argGS) (afterG pointerCell call false))) fT fS gT gS ∧
      FramedState scalarRel activeView owners call tag pointerCell.location loc .active gT gS)
    (gBody : PublicRun programT programS scalarRel resultRel activeView owners loc
      (fnGT.apply argGT) gT (fnGS.apply argGS) gS retGT finalT retGS finalS)
    (initial : FramedState scalarRel reservedView owners call tag pointerCell.location loc
      (.reserved false) t s) :
    ContinuationRun stepT stepS
      (.inl (seq (callExpr "f" argFT) (afterF pointerCell call argGT true)))
      (.inl (seq (callExpr "f" argFS) (afterF pointerCell call argGS false)))
      (asThread (afterG pointerCell call true)) (asThread (afterG pointerCell call false)) t s finalT finalS ∧
    FramedState scalarRel activeView owners call tag pointerCell.location loc .active finalT finalS ∧
    ActivatedRetag finalS call tag loc ∧
    PreservesCaller activeView owners loc gT gS finalT finalS :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.resume_f_then_g
    includesT includesS lookupFT lookupFS lookupGT lookupGS fBody activation gBody initial

/-- Transport the ownership, local allocation, and target zero needed by
the existing source-only store and publication proof. -/
theorem preserve_store_premises {view : HeapletView} {owners : CallMap} {call : CallId}
    {tag : Tag} {loc localLoc : Location} {localTag : Sparse.NumericTag} {t s t' s' : Sparse.State}
    (kept : PreservesCaller view owners loc t s t' s')
    (owned : ProtectedScalar view owners s call tag loc)
    (cleanup : LocalCleanup t s loc localLoc localTag)
    (zero : t.heap loc = some (.integer 0)) :
    ProtectedScalar view owners s' call tag loc ∧ LocalCleanup t' s' loc localLoc localTag ∧
    t'.heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.preserve_store_premises kept owned cleanup zero

/-- Compose positive selected-slot runs on both sides. -/
theorem continuation_run_append {stepT stepS : LeafStep} {firstT firstS midT midS lastT lastS : Thread}
    {t s midStateT midStateS t' s' : Sparse.State}
    (first : ContinuationRun stepT stepS firstT firstS midT midS t s midStateT midStateS)
    (next : ContinuationRun stepT stepS midT midS lastT lastS midStateT midStateS t' s') :
    ContinuationRun stepT stepS firstT firstS lastT lastS t s t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.continuation_run_append first next

/-- Lift the runs to fixed pools at one selected index. The caller supplies
thread evidence for the resumed pair. Every other slot retains its evidence. -/
theorem continuation_in_pool {stepT stepS : LeafStep} {scalarRel : ScalarRel}
    {view view' : HeapletView} {owners : CallMap}
    {threadRel : Nat → Thread → Thread → Prop} {target source : Pool}
    {i : Nat} {firstT firstS lastT lastS : Thread} {t' s' : Sparse.State}
    (related : PoolRel scalarRel view owners threadRel target source)
    (targetAt : target.threads[i]? = some firstT) (sourceAt : source.threads[i]? = some firstS)
    (run : ContinuationRun stepT stepS firstT firstS lastT lastS target.state source.state t' s')
    (state : StateRel scalarRel view' owners t' s')
    (continues : threadRel i lastT lastS) :
    ∃ nT nS, 0 < nT ∧ 0 < nS ∧
      Concurrent.PoolSteps stepT target (List.replicate nT i) (target.replace i lastT t') ∧
      Concurrent.PoolSteps stepS source (List.replicate nS i) (source.replace i lastS s') ∧
      PoolRel scalarRel view' owners threadRel (target.replace i lastT t') (source.replace i lastS s') :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.continuation_in_pool
    related targetAt sourceAt run state continues

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
