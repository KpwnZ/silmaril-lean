module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open ProtectorEnd
open ProtectedWrite (TreeEqual SparseTreeEqual)
open Entry (reservedChild newChild)

theorem root_snapshot {root : Sparse.Item} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} (clear : root.info.protector = none) (off : Int) :
    Tree.protectorEndAccesses ((childTree root loc old via child).map (Sparse.Item.project off)) child =
      if off = loc.2 then [([old, via], .read)] else [] := by
  by_cases eq : off = loc.2 <;>
    simp [Tree.protectorEndAccesses, childTree, Sparse.Item.project, Sparse.ItemInfo.path, clear,
      reservedChild, newChild, retagProtector, Sparse.Item.effective, eq]

private theorem read_byte {root : Sparse.Item} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {calls : List CallId} (live : child ∈ calls) (path : root.info.path = [old])
    (clear : root.info.protector = none) (entry : root.entries loc.2 = some ⟨.initialized, .active⟩) :
    let tree := (childTree root loc old via child).map (Sparse.Item.project loc.2)
    endByte tree calls child = some (some tree) := by
  have snapshot : Tree.protectorEndAccesses ((childTree root loc old via child).map
      (Sparse.Item.project loc.2)) child = [([old, via], .read)] := by
    simpa using root_snapshot (loc := loc) (old := old) (via := via) (child := child) clear loc.2
  have rootNode : root.project loc.2 = ⟨[old], none, ⟨.initialized, .active⟩⟩ := by
    simp [Sparse.Item.project, path, clear, Sparse.Item.effective, entry]
  have applyRead : Tree.accessNonChildren ((childTree root loc old via child).map (Sparse.Item.project loc.2))
      calls [old, via] .read = some ((childTree root loc old via child).map (Sparse.Item.project loc.2)) := by
    simp [Tree.accessNonChildren, childTree, rootNode, show
      (reservedChild [old] via child loc.2).project loc.2 =
        ⟨[old, via], some ⟨child, .strong⟩, ⟨.initialized, .reserved false⟩⟩ by
          simp [Sparse.Item.project, reservedChild, newChild, retagProtector, Sparse.ItemInfo.path, Sparse.Item.effective],
      List.mapM_cons, Node.applyAccess, accessRelation, Relation.isFromAncestor, Relation.isLocal,
      applyAccessPerm, applyAccessPermInner, afterAccessInit, protectorActive, live]
  simp [endByte, Tree.endCall, snapshot, live, applyRead]

private theorem item_entries {item : Sparse.Item} {entries : Sparse.Entries}
    (same : ∀ off, entries off = item.entries off) : { item with entries } = item := by
  rw [funext same]

private theorem read_tree {root : Sparse.Item} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {calls : List CallId} (live : child ∈ calls) (path : root.info.path = [old])
    (clear : root.info.protector = none) (entry : root.entries loc.2 = some ⟨.initialized, .active⟩) :
    endTree (childTree root loc old via child) calls child [loc.2] =
      some (childTree root loc old via child) := by
  have atByte := read_byte (old := old) (via := via) live path clear entry
  simp [endTree, List.mapM_cons, atByte, pure]
  simp [childTree, List.lookup]
  constructor <;> apply item_entries <;> intro off <;> by_cases eq : off = loc.2
  · subst off
    simp [Sparse.Item.project, Sparse.Item.effective, entry]
  · have key : (off == loc.2) = false := by simpa using eq
    simp [key]
  · subst off
    simp [Sparse.Item.project, Sparse.Item.effective, reservedChild]
  · have key : (off == loc.2) = false := by simpa using eq
    simp [key]

theorem close_plan {s : Sparse.State} {root : Sparse.Item} {loc : Location}
    {old via : Sparse.NumericTag} {child : CallId} (live : child ∈ s.calls)
    (found : s.blocks loc.1 = some (childTree root loc old via child))
    (other : ∀ b tree, b ≠ loc.1 → s.blocks b = some tree →
      ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some child)
    (path : root.info.path = [old]) (clear : root.info.protector = none)
    (entry : root.entries loc.2 = some ⟨.initialized, .active⟩) :
    (closePlan loc).Covers s.blocks child ∧
    accessAll s.blocks s.calls child (closePlan loc) = some s.blocks := by
  constructor
  · intro b tree lookup off nonempty
    by_cases here : b = loc.1
    · subst b
      cases Option.some.inj (found.symm.trans lookup)
      by_cases atByte : off = loc.2
      · simp [closePlan, atByte]
      · exact (nonempty (by simp [root_snapshot clear, atByte])).elim
    · exact (nonempty (Scoped.snapshot_empty (other b tree here lookup) off)).elim
  · have read := read_tree (old := old) (via := via) live path clear entry
    simp [accessAll, closePlan, List.mapM_cons, endBlock, found, read, pure]
    congr 1
    funext b
    by_cases here : b = loc.1
    · subst b
      simp [List.lookup, found]
    · have key : (b == loc.1) = false := by simpa using here
      simp [List.lookup, key]

theorem close_blocks {m : PhaseScheduler.Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (live : child ∈ s.calls) :
    BlocksEqual (closed s child).calls s.blocks t.blocks := by
  intro b
  by_cases here : b = loc.1
  · subst b
    rw [held.source, held.target]
    intro off
    refine ⟨rfl, ?_⟩
    intro a ha b hb tagEq
    have distinct : (root.project off).tag ≠ ((reservedChild [old] via child loc.2).project off).tag := by
      intro same
      have eq := congrArg (fun tag : Tag => tag.length) same
      simp only [Sparse.Item.project, held.rootPath] at eq
      simp [reservedChild, newChild, Sparse.ItemInfo.path] at eq
    simp only [childTree, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨rfl, .refl _⟩
    · exact (distinct tagEq).elim
    · exact (distinct tagEq.symm).elim
    · exact ⟨rfl, .refl _⟩
  · have linked := held.world.framed.related.blocks b
    cases ls : s.blocks b <;> cases rs : t.blocks b
    · trivial
    · simp [ls, rs, BlockEqual] at linked
    · simp [ls, rs, BlockEqual] at linked
    · rename_i a d
      have prior : SparseTreeEqual s.calls .forwards a d := by simpa [ls, rs, BlockEqual] using linked
      simp only [BlockEqual]
      intro off
      have emptyS := Scoped.snapshot_empty (held.sourceOther b a here ls) off
      have emptyT := Scoped.snapshot_empty (held.targetOther b d here rs) off
      obtain ⟨afterS, afterT, runS, runT, after⟩ :=
        tree_endCall_match (writer := none) live (prior off) ⟨emptyS, by simp, by simp⟩
      have hS : a.map (Sparse.Item.project off) = afterS := by
        simpa [Tree.endCall, live, emptyS] using runS
      have hT : d.map (Sparse.Item.project off) = afterT := by
        simpa [Tree.endCall, live, emptyT] using runT
      exact hS.symm ▸ hT.symm ▸ after

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
