module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.ReadClose
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Entry (ownCall)
open PhaseScheduler (Model)

private theorem parent_world {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (active : child ∈ s.calls) : Parent m (closed t child) (closed s child) := by
  let oldWorld := held.world
  let related := oldWorld.framed.related
  have distinct {c : CallId} {payload : List (Tag × Location)} (h : m.owners c = some payload) : c ≠ child := by
    rintro rfl
    rw [held.outside] at h
    cases h
  have asChild {c : CallId} {payload : List (Tag × Location)} (h : m.owners c = some payload) :
      ChildOwners m loc old via child c = some payload := by
    simpa [ChildOwners, ownCall, distinct h] using h
  have rel : StateRel m.scalarRel m.view m.owners (closed t child) (closed s child) := by
    refine ⟨related.heapDomain, close_blocks (t := t) held active, related.nextTag, related.nextCall,
      congrArg (List.filter (· != child)) related.calls, ?_, ?_, ?_⟩
    · intro l present
      rcases related.heap l present with publicValue | privateValue
      · exact .inl publicValue
      · rcases private_or_site privateValue with old | rfl
        · exact .inr old
        · exact .inl held.publicByte
    · intro c payload own
      exact List.mem_filter.mpr ⟨related.live c payload (asChild own), by simp [distinct own]⟩
    · intro c d p q tag l r atC atD inC inD
      exact related.uniqueOwner c d p q tag l r (asChild atC) (asChild atD) inC inD
  have frame : OpenCall.Frame m.view m.owners m.call m.tag m.cell.location m.loc (.reserved false)
      (closed t child) (closed s child) :=
    { oldWorld.framed.frame with
      token := by simpa [ChildOwners, ownCall, held.parent] using oldWorld.framed.frame.token }
  refine ⟨⟨rel, Scoped.wf_remove_call oldWorld.framed.wf, frame⟩, ?_⟩
  intro p hp
  let site := oldWorld.writes p hp
  obtain ⟨_, atT, fixedT⟩ := site.treeT
  obtain ⟨_, atS, fixedS⟩ := site.treeS
  have other := held.otherStores p hp
  exact ⟨site.size, site.outside, fun h => site.writable (lift_private held.outside h),
    site.allocatedT, site.allocatedS,
    ⟨_, atT, (Scoped.write_filter_call (held.targetOther _ _ other atT)).trans fixedT⟩,
    ⟨_, atS, (Scoped.write_filter_call (held.sourceOther _ _ other atS)).trans fixedS⟩⟩

theorem close {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (framesT framesS : List Source.Frame) :
    Closes m loc old via child t s framesT framesS := by
  have liveT : child ∈ t.calls := held.world.framed.related.live child [([old, via], loc)] (by simp [ChildOwners, ownCall])
  have liveS : child ∈ s.calls := held.world.framed.related.calls.symm ▸ liveT
  obtain ⟨coverT, accessT⟩ :=
    close_plan liveT held.target held.targetOther held.rootPath held.rootClear held.rootActive
  obtain ⟨coverS, accessS⟩ :=
    close_plan liveS held.source held.sourceOther held.rootPath held.rootClear held.rootActive
  obtain ⟨target, unique⟩ := Scoped.close_focus_with (program := m.targetProgram) liveT coverT accessT framesT
  have source := (Scoped.close_focus_with (program := m.sourceProgram) liveS coverS accessS framesS).1
  exact ⟨target, unique, source, parent_world held liveS, Scoped.wf_remove_call held.targetWF,
    Scoped.restored_owners held.outside, by constructor <;> simp [closed, strongProtectorActive]⟩

/-- The exact state updates used by the child and a matched peer leave
the two parent allocations available for activation. -/
theorem parent_memory {m : Model} {loc : Location} {old : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {s : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar}
    (otherReferent : loc.1 ≠ m.loc.1) (otherCell : loc.1 ≠ m.cell.location.1)
    (peerCell : p.location.1 ≠ m.cell.location.1) :
    ParentMemory m s (closed (OpenCall.overwrite (Entry.retagRoot (Entry.initCall s) loc old child root)
      p.location v) child) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [closed, OpenCall.overwrite, Entry.retagRoot, Entry.initCall, replaceBlock, otherReferent.symm]
  · simp [closed, OpenCall.overwrite, Entry.retagRoot, Entry.initCall, replaceBlock, otherCell.symm]
  · intro off
    have apart : (m.cell.location.1, off) ≠ p.location := by
      intro eq
      have same := congrArg Prod.fst eq.symm
      exact peerCell same
    simp [closed, OpenCall.overwrite, Entry.retagRoot, Entry.initCall, apart]

theorem resume_reserved {m : Model} {beforeT beforeS t s : Sparse.State}
    (before : PhaseScheduler.Aliases.Reserved m beforeT beforeS)
    (world : Parent m t s) (wfT : Source.StateWF t)
    (keptT : ParentMemory m beforeT t) (keptS : ParentMemory m beforeS s) :
    PhaseScheduler.Aliases.Reserved m t s := by
  have cell {a b : Sparse.State} (kept : ParentMemory m a b) (previous : LocalCell a m.cell.location m.cell.tag) :
      LocalCell b m.cell.location m.cell.tag := by
    refine ⟨fun off => ?_, ?_⟩
    · rw [kept.pointerBytes off]
      exact previous.cell off
    · obtain ⟨item, lookup, shape⟩ := previous.root
      exact ⟨item, kept.pointerTree.trans lookup, shape⟩
  refine ⟨world, wfT, before.size,
    ⟨before.cleanup.separate, cell keptT before.cleanup.targetCell, cell keptS before.cleanup.sourceCell⟩, ?_, ?_⟩
  · unfold Activation.CousinAllocation
    rw [keptT.referent]
    exact before.targetTree
  · unfold Activation.CousinAllocation
    rw [keptS.referent]
    exact before.sourceTree

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
