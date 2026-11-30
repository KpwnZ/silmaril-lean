module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

private theorem overwrite_domain {s : Sparse.State} {loc : Location} {old : Sparse.Scalar}
    (present : s.heap loc = some old) (value : Sparse.Scalar) (l : Location) :
    ((overwrite s loc value).heap l).isSome = (s.heap l).isSome := by
  by_cases same : l = loc
  · subst l
    simp [overwrite, present]
  · simp [overwrite, same]

private theorem overwrite_wf {s : Sparse.State} {loc : Location} {old value : Sparse.Scalar}
    (wf : Source.StateWF s) (present : s.heap loc = some old) :
    Source.StateWF (overwrite s loc value) := by
  have absent (l : Location) : (overwrite s loc value).heap l = none ↔ s.heap l = none := by
    by_cases same : l = loc
    · subst l
      simp [overwrite, present]
    · simp [overwrite, same]
  have occupied (l : Location) : (overwrite s loc value).heap l ≠ none ↔ s.heap l ≠ none :=
    not_congr (absent l)
  refine { wf with metadata := ?_, roots := ?_ }
  · refine { wf.metadata with heapFinite := ?_, sameBlocks := ?_ }
    · obtain ⟨keys, covers⟩ := wf.metadata.heapFinite
      exact ⟨keys, fun l found => covers l ((occupied l).mp found)⟩
    · intro b
      change (s.blocks.layout b).isSome = true ↔ _
      rw [wf.metadata.sameBlocks b]
      exact exists_congr fun off => (occupied (b, off)).symm
  · intro b tree block root member rootPath off
    have before := wf.roots b tree block root member rootPath off
    generalize root.entries off = entry at before ⊢
    cases entry with
    | none => exact (absent (b, off)).mpr before
    | some p =>
      obtain ⟨init, perm⟩ := p
      cases init <;> cases perm <;> first
        | exact before
        | exact (absent (b, off)).mpr before
        | exact (occupied (b, off)).mpr before

private theorem overwrite_rel {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {oldT oldS newT newS : Sparse.Scalar}
    (related : StateRel scalarRel view owners t s)
    (presentT : t.heap loc = some oldT) (presentS : s.heap loc = some oldS)
    (values : scalarRel newT newS) :
    StateRel scalarRel view owners (overwrite t loc newT) (overwrite s loc newS) := by
  refine { related with heapDomain := ?_, heap := ?_ }
  · intro l
    rw [overwrite_domain presentT, overwrite_domain presentS, related.heapDomain]
  · intro l present
    by_cases same : l = loc
    · subst l
      left
      intro v lookup
      have eq : newT = v := by simpa [overwrite] using lookup
      exact ⟨newS, by simp [overwrite], eq ▸ values⟩
    · have hit : (t.heap l).isSome = true := by simpa [overwrite, same] using present
      rcases related.heap l hit with pub | priv
      · left
        simpa [PublicAt, overwrite, same] using pub
      · exact Or.inr priv

theorem frame_activated {view : HeapletView} {owners : CallMap} {call : CallId}
    {tag : Tag} {pointerCell loc : Location} {t s : Sparse.State}
    (frame : Frame view owners call tag pointerCell loc .active t s) :
    ActivatedRetag s call tag loc := by
  obtain ⟨tree, item, found, member, path, protector, atSite⟩ := frame.protectedEntry
  exact ⟨⟨tree, item, found, member, path, protector, congrArg LazyPermission.permission atSite⟩,
    frame.footprint⟩

private theorem caller_refl (view : HeapletView) (owners : CallMap) (loc : Location)
    (t s : Sparse.State) : PreservesCaller view owners loc t s t s :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

private theorem caller_trans {view : HeapletView} {owners : CallMap} {loc : Location}
    {t s midT midS t' s' : Sparse.State}
    (first : PreservesCaller view owners loc t s midT midS)
    (next : PreservesCaller view owners loc midT midS t' s') :
    PreservesCaller view owners loc t s t' s' :=
  ⟨fun l held => ⟨(next.heaplets l held).1.trans (first.heaplets l held).1,
    (next.heaplets l held).2.trans (first.heaplets l held).2⟩,
    fun l => (next.targetDomain l).trans (first.targetDomain l),
    fun l => (next.sourceDomain l).trans (first.sourceDomain l),
    next.targetBlocks.trans first.targetBlocks, next.sourceBlocks.trans first.sourceBlocks⟩

private theorem public_head_frames {targetProgram sourceProgram : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {pointerCell loc : Location} {phase : Permission}
    {t s t' s' : Sparse.State} {et es et' es' : Source.Expr}
    (step : PublicHead targetProgram sourceProgram scalarRel view owners loc et t et' t' es s es' s')
    (framed : FramedState scalarRel view owners call tag pointerCell loc phase t s) :
    FramedState scalarRel view owners call tag pointerCell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' := by
  cases step with
  | pure => exact ⟨framed, caller_refl view owners loc t s⟩
  | @write _ _ p _ _ valueT valueS _ _ _ offSite writable presentT presentS _ _ _ _ values =>
    have kept : PreservesCaller view owners loc t s (overwrite t p.location valueT)
        (overwrite s p.location valueS) := by
      refine ⟨?_, overwrite_domain presentT valueT, overwrite_domain presentS valueS, rfl, rfl⟩
      intro l privateOrSite
      have outside : l ≠ p.location := by
        rintro rfl
        exact privateOrSite.elim offSite writable
      simp [overwrite, outside]
    obtain ⟨sameT, sameS⟩ := kept.heaplets pointerCell (Or.inr (Or.inl framed.frame.localCell))
    exact ⟨⟨overwrite_rel framed.related presentT presentS values, overwrite_wf framed.wf presentS,
      { framed.frame with
        targetPointer := sameT.trans framed.frame.targetPointer
        sourcePointer := sameS.trans framed.frame.sourcePointer }⟩, kept⟩

private theorem fixed_write {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {old value : Sparse.Scalar} {tree : Sparse.Tree}
    (size : p.size = 1) (present : s.heap p.location = some old)
    (block : s.blocks p.location.1 = some tree)
    (write : ProtectedWrite.write tree s.calls p = some tree) :
    Head program (.write (.place p) (.val [value])) s (.val [.poison])
      (overwrite s p.location value) [] := by
  have unchanged : replaceBlock s.blocks p.location.1 tree = s.blocks := by
    funext b
    by_cases same : b = p.location.1
    · simp [replaceBlock, same, block]
    · simp [replaceBlock, same]
  simpa only [unchanged, overwrite] using
    (Head.write (program := program) (value := value) size present block write)

private theorem public_head_steps {targetProgram sourceProgram : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {loc : Location}
    {t s t' s' : Sparse.State} {et es et' es' : Source.Expr}
    (step : PublicHead targetProgram sourceProgram scalarRel view owners loc et t et' t' es s es' s') :
    Head targetProgram et t et' t' [] ∧ Head sourceProgram es s es' s' [] := by
  cases step with
  | pure target source => exact ⟨.pure target, .pure source⟩
  | write size _ _ presentT presentS blockT blockS accessT accessS _ =>
    exact ⟨fixed_write size presentT blockT accessT, fixed_write size presentS blockS accessS⟩

theorem public_head_match {targetProgram sourceProgram : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {pointerCell loc : Location} {phase : Permission}
    {t s t' s' : Sparse.State} {et es et' es' : Source.Expr}
    (step : PublicHead targetProgram sourceProgram scalarRel view owners loc et t et' t' es s es' s')
    (framed : FramedState scalarRel view owners call tag pointerCell loc phase t s) :
    Head targetProgram et t et' t' [] ∧ Head sourceProgram es s es' s' [] ∧
      FramedState scalarRel view owners call tag pointerCell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' := by
  obtain ⟨target, source⟩ := public_head_steps step
  exact ⟨target, source, public_head_frames step framed⟩

private theorem seq_step {program : Program} {s s' : Sparse.State} {e e' rest : Source.Expr}
    {frames : List Source.Frame} (step : Head program e s e' s' []) :
    leaf program s (seq (Source.fill frames e) rest) (.inl (seq (Source.fill frames e') rest)) s' := by
  refine ⟨seq (Source.fill frames e') rest, ⟨frames ++ [.letRhs none rest], e, e', ?_, ?_, step⟩, rfl⟩
  all_goals simp [Source.fill, List.foldl_append, Source.Frame.fill, seq]

private theorem result_lookup (r : Source.Result) : Expr.toResult r.toExpr = some r := by cases r <;> rfl

private theorem discard_result {program : Program} {s : Sparse.State} {r : Source.Result}
    {rest : Source.Expr} :
    leaf program s (seq r.toExpr rest) (asThread rest) s :=
  ⟨rest, ⟨[], seq r.toExpr rest, rest, rfl, rfl, .pure (.letPS (result_lookup r))⟩, rfl⟩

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
    PreservesCaller view owners loc t s finalT finalS := by
  have framed_body {eT eS t s} (run : PublicRun targetProgram sourceProgram scalarRel resultRel
      view owners loc eT t eS s rt finalT rs finalS)
      (f : FramedState scalarRel view owners call tag pointerCell loc phase t s) :
      ∃ n, Concurrent.LocalSteps (leaf targetProgram) n (.inl (seq eT restT)) t
          (asThread restT) finalT ∧
        Concurrent.LocalSteps (leaf sourceProgram) n (.inl (seq eS restS)) s
          (asThread restS) finalS ∧
        resultRel rt rs ∧ FramedState scalarRel view owners call tag pointerCell loc phase finalT finalS ∧
        PreservesCaller view owners loc t s finalT finalS := by
    clear body framed
    induction run with
    | ret returns =>
      exact ⟨1, .cons discard_result .refl, .cons discard_result .refl, returns, f, caller_refl view owners loc _ _⟩
    | step step _ ih =>
      obtain ⟨nextFrame, nextHeap⟩ := public_head_frames step f
      obtain ⟨n, runT, runS, returns, finalFrame, finalHeap⟩ := ih nextFrame
      obtain ⟨stepT, stepS⟩ := public_head_steps step
      exact ⟨n + 1, .cons (seq_step stepT) runT, .cons (seq_step stepS) runS, returns, finalFrame,
        caller_trans nextHeap finalHeap⟩
  obtain ⟨n, runT, runS, returns, finalFrame, finalHeap⟩ := framed_body body framed
  exact ⟨⟨⟨n + 1, Nat.zero_lt_succ _, .cons (seq_step (frames := []) (.pure (.callPS lookupT))) runT⟩,
    ⟨n + 1, Nat.zero_lt_succ _, .cons (seq_step (frames := []) (.pure (.callPS lookupS))) runS⟩⟩,
    returns, finalFrame, finalHeap⟩

private theorem lift_local {p : Program} {step : LeafStep} (includes : Includes step p)
    {n : Nat} {first last : Thread} {s s' : Sparse.State}
    (run : Concurrent.LocalSteps (leaf p) n first s last s') :
    Concurrent.LocalSteps step n first s last s' := by
  induction run with
  | refl => exact .refl
  | cons head _ ih => exact .cons (includes head) ih

private theorem append_local {step : LeafStep} {n m : Nat} {first mid last : Thread}
    {s sm s' : Sparse.State} (firstRun : Concurrent.LocalSteps step n first s mid sm)
    (nextRun : Concurrent.LocalSteps step m mid sm last s') :
    Concurrent.LocalSteps step (m + n) first s last s' := by
  induction firstRun with
  | refl => exact nextRun
  | cons head _ ih => exact .cons head (ih nextRun)

theorem continuation_run_append {stepT stepS : LeafStep} {firstT firstS midT midS lastT lastS : Thread}
    {t s midStateT midStateS t' s' : Sparse.State}
    (first : ContinuationRun stepT stepS firstT firstS midT midS t s midStateT midStateS)
    (next : ContinuationRun stepT stepS midT midS lastT lastS midStateT midStateS t' s') :
    ContinuationRun stepT stepS firstT firstS lastT lastS t s t' s' := by
  obtain ⟨nT, posT, runT⟩ := first.target
  obtain ⟨nS, posS, runS⟩ := first.source
  obtain ⟨mT, _, nextT⟩ := next.target
  obtain ⟨mS, _, nextS⟩ := next.source
  exact ⟨⟨mT + nT, by omega, append_local runT nextT⟩, ⟨mS + nS, by omega, append_local runS nextS⟩⟩

private theorem lift_runs {programT programS : Program} {stepT stepS : LeafStep}
    {firstT firstS lastT lastS : Thread} {t s t' s' : Sparse.State}
    (includesT : Includes stepT programT) (includesS : Includes stepS programS)
    (run : ContinuationRun (leaf programT) (leaf programS) firstT firstS lastT lastS t s t' s') :
    ContinuationRun stepT stepS firstT firstS lastT lastS t s t' s' := by
  obtain ⟨nT, posT, runT⟩ := run.target
  obtain ⟨nS, posS, runS⟩ := run.source
  exact ⟨⟨nT, posT, lift_local includesT runT⟩, ⟨nS, posS, lift_local includesS runS⟩⟩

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
    PreservesCaller activeView owners loc gT gS finalT finalS := by
  obtain ⟨runF, _, framedF, _⟩ := resume_call (restT := afterF pointerCell call argGT true)
    (restS := afterF pointerCell call argGS false) lookupFT lookupFS fBody initial
  obtain ⟨runActivation, framedG⟩ := activation framedF
  obtain ⟨runG, _, finalFrame, kept⟩ := resume_call (restT := afterG pointerCell call true)
    (restS := afterG pointerCell call false) lookupGT lookupGS gBody framedG
  exact ⟨continuation_run_append (continuation_run_append (lift_runs includesT includesS runF) runActivation)
    (lift_runs includesT includesS runG), finalFrame, frame_activated finalFrame.frame, kept⟩

private theorem preserve_local_cell {s s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (domain : ∀ l, (s'.heap l).isSome = (s.heap l).isSome)
    (blocks : s'.blocks = s.blocks) (cell : LocalCell s loc tag) : LocalCell s' loc tag := by
  refine ⟨?_, ?_⟩
  · intro off
    rw [domain]
    exact cell.cell off
  · rw [blocks]
    exact cell.root

theorem preserve_store_premises {view : HeapletView} {owners : CallMap} {call : CallId}
    {tag : Tag} {loc localLoc : Location} {localTag : Sparse.NumericTag} {t s t' s' : Sparse.State}
    (kept : PreservesCaller view owners loc t s t' s')
    (owned : ProtectedScalar view owners s call tag loc)
    (cleanup : LocalCleanup t s loc localLoc localTag)
    (zero : t.heap loc = some (.integer 0)) :
    ProtectedScalar view owners s' call tag loc ∧ LocalCleanup t' s' loc localLoc localTag ∧
    t'.heap loc = some (.integer 0) := by
  refine ⟨⟨?_, owned.uniqueActive, owned.owned, ?_, ?_⟩,
    ⟨cleanup.separate, preserve_local_cell kept.targetDomain kept.targetBlocks cleanup.targetCell,
      preserve_local_cell kept.sourceDomain kept.sourceBlocks cleanup.sourceCell⟩,
    (kept.heaplets loc (Or.inl rfl)).1.trans zero⟩
  · rw [kept.sourceDomain]
    exact owned.allocated
  · rw [kept.sourceBlocks]
    exact owned.childrenDisabled
  · rw [kept.sourceBlocks]
    exact owned.cousins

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
      PoolRel scalarRel view' owners threadRel (target.replace i lastT t') (source.replace i lastS s') := by
  obtain ⟨nT, posT, runT⟩ := run.target
  obtain ⟨nS, posS, runS⟩ := run.source
  refine ⟨nT, nS, posT, posS, runT.toPool targetAt, runS.toPool sourceAt,
    ⟨state, by simpa [Concurrent.Pool.replace] using related.length, ?_⟩⟩
  intro j t s targetHit sourceHit
  have boundT := List.getElem?_eq_some_iff.mp targetAt
  have boundS := List.getElem?_eq_some_iff.mp sourceAt
  by_cases same : j = i
  · subst j
    simp [Concurrent.Pool.replace, boundT.1, boundS.1] at targetHit sourceHit
    subst t
    subst s
    exact continues
  · simp [Concurrent.Pool.replace, Ne.symm same] at targetHit sourceHit
    exact related.threads j t s targetHit sourceHit

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
