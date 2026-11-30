module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped
open ProtectorEnd
open PhaseScheduler.Peer (StablePermit)
open Entry (NoProtector ownCall)

theorem active_closed {calls : List CallId} {protector : Option Protector} {child : CallId}
    (other : protector.map Protector.call ≠ some child) :
    protectorActive (calls.filter (· != child)) protector = protectorActive calls protector := by
  cases protector with
  | none => rfl
  | some prot =>
    have different : prot.call ≠ child := fun eq => other (congrArg some eq)
    simp [protectorActive, different]

theorem snapshot_empty {tree : Sparse.Tree} {child : CallId}
    (empty : ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some child) (off : Int) :
    Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) child = [] := by
  unfold Tree.protectorEndAccesses
  apply List.filterMap_eq_nil_iff.mpr
  intro node member
  obtain ⟨item, mem, rfl⟩ := List.mem_map.mp member
  have absent : (item.info.protector.map Protector.call == some child) = false := by
    simpa using empty item mem
  simp only [Sparse.Item.project, absent, Bool.false_and, Bool.false_eq_true, ite_false]

@[expose] def emptyPlan : EndPlan := ⟨[], fun _ => []⟩

theorem empty_cover {s : Sparse.State} {child : CallId} (empty : NoProtector s child) :
    emptyPlan.Covers s.blocks child := by
  intro b tree lookup off nonempty
  exact (nonempty (snapshot_empty (empty b tree lookup) off)).elim

theorem empty_access (s : Sparse.State) (child : CallId) :
    accessAll s.blocks s.calls child emptyPlan = some s.blocks := rfl

theorem write_filter_call {s : Sparse.State} {child : CallId} {p : Sparse.Place} {tree : Sparse.Tree}
    (empty : ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some child) :
    ProtectedWrite.write tree (closed s child).calls p = ProtectedWrite.write tree s.calls p := by
  have itemEq (via : Tag) (item : Sparse.Item) (member : item ∈ tree) :
      ProtectedWrite.writeItem (closed s child).calls via p.offsets item =
        ProtectedWrite.writeItem s.calls via p.offsets item := by
    have access (off : Int) : ProtectedWrite.writeAt (closed s child).calls via item off =
        ProtectedWrite.writeAt s.calls via item off := by
      unfold ProtectedWrite.writeAt
      rw [closed, active_closed (empty item member)]
    simp only [ProtectedWrite.writeItem, access]
  have scan (via : Tag) (items : Sparse.Tree) (part : ∀ i ∈ items, i ∈ tree) :
      items.mapM (ProtectedWrite.writeItem (closed s child).calls via p.offsets) =
        items.mapM (ProtectedWrite.writeItem s.calls via p.offsets) := by
    induction items with
    | nil => rfl
    | cons item rest ih =>
      rw [List.mapM_cons, List.mapM_cons, itemEq via item (part item (by simp)),
        ih (fun i mem => part i (List.mem_cons_of_mem _ mem))]
  unfold ProtectedWrite.write
  split
  · rfl
  · cases tree.find? (fun item => item.info.tag == p.tag) with
    | none => rfl
    | some accessed => exact scan accessed.info.path tree (fun _ mem => mem)

theorem write_closed {s : Sparse.State} {child : CallId} {p : Sparse.Place} {tree : Sparse.Tree}
    (empty : NoProtector s child) (lookup : s.blocks p.location.1 = some tree) :
    ProtectedWrite.write tree (closed s child).calls p = ProtectedWrite.write tree s.calls p :=
  write_filter_call (empty _ _ lookup)

theorem wf_remove_call {s : Sparse.State} {child : CallId}
    (wf : Source.StateWF s) : Source.StateWF (closed s child) := by
  have active {prot : Option Protector} (h : protectorActive (closed s child).calls prot = true) :
      protectorActive s.calls prot = true := by
    cases prot with
    | none => cases h
    | some p =>
      have member : p.call ∈ (closed s child).calls := by simpa [protectorActive] using h
      simpa [protectorActive] using (List.mem_filter.mp member).1
  refine { wf with metadata := ?_, protectedParents := ?_, noActiveCousins := ?_ }
  · exact ⟨wf.metadata.blocksFinite, wf.metadata.heapFinite, wf.metadata.callsUnique.filter _,
      fun call live => wf.metadata.callsFresh call ((List.mem_filter.mp live).1),
      wf.metadata.treeValid, wf.metadata.tagsUnique, wf.metadata.sameBlocks⟩
  · intro b tree lookup parent hp current hc path off initialized guarded
    exact wf.protectedParents b tree lookup parent hp current hc path off initialized (active guarded)
  · intro b tree lookup first hf second hs cousin off marked
    apply wf.noActiveCousins b tree lookup first hf second hs cousin off
    rcases marked with wasActive | ⟨permission, init⟩
    · exact .inl wasActive
    · exact .inr ⟨permission.imp active id, init⟩

theorem wf_closed {s : Sparse.State} {child : CallId} (_empty : NoProtector s child)
    (wf : Source.StateWF s) : Source.StateWF (closed s child) :=
  wf_remove_call wf

theorem peer_closed {s : Sparse.State} {child : CallId} {p : Sparse.Place} (permit : StablePermit p s) :
    StablePermit p (closed s child) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.preserve (before := s) ⟨rfl, rfl⟩ permit

theorem peer_opened {s : Sparse.State} {p : Sparse.Place} (permit : StablePermit p s) :
    StablePermit p (Entry.initCall s) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.preserve (before := s) ⟨rfl, rfl⟩ permit

theorem heap_private {owners : CallMap} {view : HeapletView} {child : CallId} {loc : Location}
    (before : view.privateAt (ownCall owners child []) loc) :
    view.privateAt owners loc := by
  rcases before with localAt | ⟨c, tag, payload, active, token, mem⟩
  · exact .inl localAt
  · refine .inr ⟨c, tag, payload, active, ?_, mem⟩
    by_cases same : c = child
    · have eq : [] = payload := by simpa [ownCall, same] using token
      rw [← eq] at mem
      cases mem
    · simpa [ownCall, same] using token

theorem restored_owners {owners : CallMap} {child : CallId} {payload : List (Tag × Location)}
    (absent : owners child = none) : (ownCall owners child payload).erase child = owners := by
  funext call
  by_cases eq : call = child
  · subst call
    simp [CallMap.erase, absent]
  · simp [CallMap.erase, ownCall, eq]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
