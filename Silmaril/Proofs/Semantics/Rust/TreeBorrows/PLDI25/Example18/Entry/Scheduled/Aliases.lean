module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open PhaseScheduler (Active Model runtimePool entryT entryS RelatedPrograms)
open Concurrent (LocalSteps PoolSteps PoolSafe)

private theorem metadata_step {program : OpenCall.Program} {s s' : Sparse.State} {e : Source.Expr}
    {next : Thread} (step : Activation.Step program s e next s') :
    s'.calls.Sublist s.calls ∧ s'.nextTag = s.nextTag ∧ s'.nextCall = s.nextCall := by
  rcases step with ⟨_, ⟨_, _, _, _, _, head⟩, _⟩ |
    ⟨_, ⟨_, _, _, _, _, head⟩, _⟩ | ⟨_, ⟨_, _, _, _, _, head⟩, _⟩
  · cases head <;> exact ⟨List.Sublist.refl _, rfl, rfl⟩
  · rcases head with prefixHead | exitHead
    · cases prefixHead <;> exact ⟨List.Sublist.refl _, rfl, rfl⟩
    · cases exitHead with
      | letPS => exact ⟨List.Sublist.refl _, rfl, rfl⟩
      | headImpure _ bor =>
        cases bor
        exact ⟨List.filter_sublist, rfl, rfl⟩
  · cases head with
    | derefPS => exact ⟨List.Sublist.refl _, rfl, rfl⟩
    | copyBind copy => cases copy <;> exact ⟨List.Sublist.refl _, rfl, rfl⟩

private theorem metadata_run {program : OpenCall.Program} {s s' : Sparse.State} {first last : Thread}
    {n : Nat} (run : LocalSteps (Activation.Step program) n first s last s') :
    s'.calls.Sublist s.calls ∧ s'.nextTag = s.nextTag ∧ s'.nextCall = s.nextCall := by
  induction run with
  | refl => exact ⟨List.Sublist.refl _, rfl, rfl⟩
  | cons step _ ih =>
    obtain ⟨calls, tag, call⟩ := metadata_step step
    exact ⟨ih.1.trans calls, ih.2.1.trans tag, ih.2.2.trans call⟩

private theorem wf_after_callee {s s' : Sparse.State} (wf : Source.StateWF s)
    (domain : ∀ l, (s'.heap l).isSome = (s.heap l).isSome) (blocks : s'.blocks = s.blocks)
    (calls : s'.calls.Sublist s.calls) (tag : s'.nextTag = s.nextTag) (call : s'.nextCall = s.nextCall) :
    Source.StateWF s' := by
  have absent (l : Location) : s'.heap l = none ↔ s.heap l = none := by
    simp only [← Option.not_isSome_iff_eq_none, domain l]
  have live {p : Option Protector} (h : protectorActive s'.calls p = true) :
      protectorActive s.calls p = true := by
    cases p with
    | none => simp [protectorActive] at h
    | some prot =>
      have mem : prot.call ∈ s'.calls := by simpa [protectorActive] using h
      simpa [protectorActive] using calls.subset mem
  have transfer (i : Sparse.Item) (off : Int) :
      Source.activeOrProtectedInit s'.calls i off → Source.activeOrProtectedInit s.calls i off := by
    rintro (active | ⟨prot | perm, initialized⟩)
    · exact Or.inl active
    · exact Or.inr ⟨Or.inl (live prot), initialized⟩
    · exact Or.inr ⟨Or.inr perm, initialized⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blocks, tag, call]
    obtain ⟨keys, covers⟩ := wf.metadata.heapFinite
    exact { wf.metadata with
      heapFinite := ⟨keys, fun l h => covers l (mt (absent l).mpr h)⟩
      callsUnique := calls.nodup wf.metadata.callsUnique
      callsFresh := fun c mem => wf.metadata.callsFresh c (calls.subset mem)
      sameBlocks := fun b => (wf.metadata.sameBlocks b).trans
        (exists_congr fun off => not_congr (absent (b, off)).symm) }
  · rw [blocks]
    exact wf.items
  · rw [blocks]
    intro b tree lookup root member ancestry off
    have old := wf.roots b tree lookup root member ancestry off
    generalize root.entries off = entry at old ⊢
    cases entry with
    | none => exact (absent (b, off)).mpr old
    | some p =>
      obtain ⟨init, permission⟩ := p
      cases init <;> cases permission <;> first
        | exact old
        | exact (absent (b, off)).mpr old
        | exact (mt (absent (b, off)).mp old)
  · rw [blocks]
    exact wf.moreInit
  · rw [blocks]
    exact wf.moreActive
  · rw [blocks]
    intro b tree lookup a ma c mc parent off initialized prot
    exact wf.protectedParents b tree lookup a ma c mc parent off initialized (live prot)
  · rw [blocks]
    intro b tree lookup a ma c mc cousin off initialized active
    exact wf.noActiveCousins b tree lookup a ma c mc cousin off (transfer a off initialized) active

private theorem keep_local {s s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (domain : ∀ l, (s'.heap l).isSome = (s.heap l).isSome) (blocks : s'.blocks = s.blocks)
    (cell : LocalCell s loc tag) : LocalCell s' loc tag := by
  refine ⟨fun off => (domain (loc.1, off)) ▸ cell.cell off, ?_⟩
  rw [blocks]
  exact cell.root

theorem preserve_alias_caller {program : OpenCall.Program} {view : HeapletView} {owners : CallMap}
    {t s t' s' : Sparse.State} {loc : Location} {cell : Sparse.Place}
    {root via : Sparse.NumericTag} {call : CallId} {n : Nat} {first last : Thread}
    (wf : Source.StateWF t) (run : LocalSteps (Activation.Step program) n first t last t')
    (kept : OpenCall.PreservesCaller view owners loc t s t' s')
    (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (targetCousins : Activation.CousinAllocation t loc root via call)
    (sourceCousins : Activation.CousinAllocation s loc root via call) :
    Source.StateWF t' ∧ LocalCleanup t' s' loc cell.location cell.tag ∧
      Activation.CousinAllocation t' loc root via call ∧ Activation.CousinAllocation s' loc root via call := by
  obtain ⟨calls, tag, counter⟩ := metadata_run run
  refine ⟨wf_after_callee wf kept.targetDomain kept.targetBlocks calls tag counter,
    ⟨cleanup.separate, keep_local kept.targetDomain kept.targetBlocks cleanup.targetCell,
      keep_local kept.sourceDomain kept.sourceBlocks cleanup.sourceCell⟩, ?_, ?_⟩
  · simpa only [Activation.CousinAllocation, kept.targetBlocks] using targetCousins
  · simpa only [Activation.CousinAllocation, kept.sourceBlocks] using sourceCousins

private theorem singleton_run {step : OpenCall.LeafStep} {s s' : Sparse.State} {first last : Thread} {n : Nat}
    (run : LocalSteps step n first s last s') :
    PoolSteps step (runtimePool (first, s)) (List.replicate n 0) (runtimePool (last, s')) :=
  run.toPool (i := 0) rfl

theorem preserve_public_store {m : Model} {t s : Sparse.State} {p : Sparse.Place}
    (store : Callee.PublicStore m.view m.owners m.loc t s p)
    (outside : p.location.1 ≠ m.loc.1) :
    Callee.PublicStore m.activeView m.owners m.loc
      (Activation.activatedCousinState t m.loc m.root m.via 0)
      (Activation.activatedCousinState s m.loc m.root m.via 10) p := by
  refine ⟨store.size, store.outside, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (localCell | ⟨c, tag, payload, active, token, member⟩)
    · exact store.writable (Or.inl localCell)
    · rcases active with ⟨_, here⟩ | old
      · exact store.outside here
      · exact store.writable (Or.inr ⟨c, tag, payload, old, token, member⟩)
  · simpa [Activation.activatedCousinState, OpenCall.overwrite, store.outside] using store.allocatedT
  · simpa [Activation.activatedCousinState, OpenCall.overwrite, store.outside] using store.allocatedS
  · simpa [Activation.activatedCousinState, OpenCall.overwrite, outside] using store.treeT
  · simpa [Activation.activatedCousinState, OpenCall.overwrite, outside] using store.treeS

private theorem old_cousin_kept {m : Model} {s entryF afterF : Sparse.State}
    (existing : ∃ r cousin tail, s.blocks m.loc.1 = some (r :: cousin :: tail))
    (replay : RetagReplay s entryF m.loc m.root m.via m.call)
    (blocks : afterF.blocks = entryF.blocks)
    (shape : Activation.CousinAllocation afterF m.loc m.root m.via m.call) :
    ∃ r cousin tail, s.blocks m.loc.1 = some (r :: cousin :: tail) ∧
      accessRelation cousin.info.path m.tag = .cousin ∧
      (Activation.activatedCousinState afterF m.loc m.root m.via 10).blocks m.loc.1 =
        some ((r :: reservedChild [m.root] m.via m.call m.loc.2 :: cousin :: tail).map
          (Activation.activateCousinItem m.root m.via m.loc.2)) := by
  obtain ⟨root, cousin, tail, incoming⟩ := existing
  obtain ⟨r, aliases, oldTree, _, _, newTree⟩ := replay.ordered
  rw [incoming] at oldTree
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj oldTree)
  have found : afterF.blocks m.loc.1 =
      some (root :: reservedChild [m.root] m.via m.call m.loc.2 :: cousin :: tail) :=
    congrFun blocks _ |>.trans newTree
  obtain ⟨_, _, items, tree, cousins⟩ := shape
  rw [found] at tree
  have same := (List.cons.inj (List.cons.inj (Option.some.inj tree)).2).2
  subst items
  exact ⟨root, cousin, tail, incoming, cousins cousin List.mem_cons_self,
    by simp [Activation.activatedCousinState, found]⟩

theorem init_call_to_active_with_aliases {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (existing : ∃ r cousin tail, s.blocks loc.1 = some (r :: cousin :: tail))
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (installedF : ∃ fn, programS "f" = some fn)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step programS) (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS afterFT afterFS activeT activeS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      AliasedActivationRun m t s atFT atFS afterFT afterFS activeT activeS := by
  obtain ⟨block, atFT, atFS, runT, runS, framed, wfEntryT, cleanup, _, _, replayT, replayS,
    shapeT, shapeS, fresh, outsideT, outsideS⟩ :=
    Allocation.init_allocate_retag_with_aliases (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS
  let m := model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have entryRunT : Prefix programT 12 (initial t loc old argFT argGT true) (entryT m atFT) :=
    of_steps runT rfl
  have entryRunS : Prefix programS 12 (initial s loc old argFS argGS false) (entryS m atFS) :=
    of_steps runS rfl
  have programs : RelatedPrograms m := ⟨tables, argsF, argsG, otherBlocks, zeroRel⟩
  have beforeFSafe : PoolSafe (Activation.Step programS) (runtimePool (entryS m atFS)) :=
    source_handoff_safe programs entryRunS safe
  have world : Callee.World allowed scalarRel m.view m.owners m.call m.tag m.cell.location
      m.loc (.reserved false) atFT atFS := by
    refine ⟨framed, fun p permitted => ?_⟩
    exact public_store_after_entry wfT wfS fresh outsideT outsideS
      (otherBlocks p permitted) (writes p permitted)
  obtain ⟨afterFT, afterFS, rt, rs, fRun, result, afterWorld, kept⟩ := Callee.complete_call
    (name := "f") (restT := m.restFT) (restS := m.restFS) tables argsF installedF world
  obtain ⟨nT, _, fT⟩ := fRun.target
  obtain ⟨nS, _, fS⟩ := fRun.source
  have fs : PoolSteps (Activation.Step programS) (runtimePool (entryS m atFS)) (List.replicate nS 0)
      (runtimePool (asThread m.restFS, afterFS)) := singleton_run fS
  have safeAfterF : PoolSafe (Activation.Step programS) (runtimePool (asThread m.restFS, afterFS)) := by
    intro schedule last run i e lookup
    exact beforeFSafe (Adequacy.append_steps fs run) lookup
  obtain ⟨wfAfterT, keptCleanup, afterShapeT, afterShapeS⟩ :=
    preserve_alias_caller wfEntryT fT kept cleanup shapeT shapeS
  obtain ⟨actT, actS, activeFrame, wfActive, owned, activeCleanup, zero⟩ :=
    Activation.activate_after_f_of_safe (programT := programT) (i := 0) argGT argGS rfl beforeFSafe fs
      afterWorld.framed wfAfterT rfl keptCleanup afterShapeT afterShapeS
  let activeT := Activation.activatedCousinState afterFT m.loc m.root m.via 0
  let activeS := Activation.activatedCousinState afterFS m.loc m.root m.via 10
  have activation : PoolSteps (Activation.Step programS) (runtimePool (asThread m.restFS, afterFS))
      (List.replicate 4 0) (runtimePool (.inl m.atGS, activeS)) := actS
  have safeBeforeG : PoolSafe (Activation.Step programS) (runtimePool (.inl m.atGS, activeS)) := by
    intro schedule last run i e lookup
    exact safeAfterF (Adequacy.append_steps activation run) lookup
  have active : Active m activeT activeS :=
    ⟨⟨activeFrame, fun p allowed => preserve_public_store (afterWorld.writes p allowed) (otherBlocks p allowed)⟩,
      owned, activeCleanup, zero, rfl⟩
  refine ⟨block, atFT, atFS, afterFT, afterFS, activeT, activeS, entryRunT, entryRunS,
    replayT, replayS, afterShapeT, afterShapeS, afterWorld.framed, wfAfterT, keptCleanup,
    ⟨rt, rs, result, fRun⟩, safeAfterF, safeBeforeG,
    ?_, ?_, active, wfActive, old_cousin_kept existing replayS kept.sourceBlocks afterShapeS⟩
  · refine ⟨12 + (nT + 4), ?_⟩
    have run := Adequacy.append_steps (Adequacy.prefix_run entryRunT)
      (Adequacy.append_steps (Adequacy.lift_run (singleton_run fT)) (Adequacy.lift_run (singleton_run actT)))
    simp only [List.replicate_append_replicate] at run
    exact run
  · refine ⟨12 + (nS + 4), ?_⟩
    have run := Adequacy.append_steps (Adequacy.prefix_run entryRunS)
      (Adequacy.append_steps (Adequacy.lift_run fs) (Adequacy.lift_run activation))
    simp only [List.replicate_append_replicate] at run
    exact run

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases
