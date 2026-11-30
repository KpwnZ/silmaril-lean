module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Trace

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
open OpenCall (overwrite)
open ProtectorEnd (accessAll endBlock endTree endByte)

private theorem writeItem_calls {item : Sparse.Item} (none : item.info.protector = none)
    (calls calls' : List CallId) (via : Tag) (offsets : List Int) :
    ProtectedWrite.writeItem calls via offsets item = ProtectedWrite.writeItem calls' via offsets item := by
  have atOffset (off : Int) :
      ProtectedWrite.writeAt calls via item off = ProtectedWrite.writeAt calls' via item off := by
    simp [ProtectedWrite.writeAt, none, protectorActive]
  simp only [ProtectedWrite.writeItem, atOffset]

private theorem write_calls {p : Sparse.Place} {tree : Sparse.Tree}
    (unprotected : ∀ item ∈ tree, item.info.protector = none) (calls calls' : List CallId) :
    ProtectedWrite.write tree calls p = ProtectedWrite.write tree calls' p := by
  have mapSame (items : Sparse.Tree) (sub : ∀ item ∈ items, item ∈ tree) (via : Tag) :
      items.mapM (ProtectedWrite.writeItem calls via p.offsets) =
      items.mapM (ProtectedWrite.writeItem calls' via p.offsets) := by
    induction items with
    | nil => rfl
    | cons item tail ih =>
      have same := writeItem_calls (unprotected item (sub item (by simp))) calls calls' via p.offsets
      simp only [List.mapM_cons, same, ih (fun child mem => sub child (by simp [mem]))]
  unfold ProtectedWrite.write
  split
  · rfl
  · cases chosen : tree.find? (fun item => item.info.tag == p.tag)
    · rfl
    · exact mapSame tree (fun _ h => h) _

theorem preserve {p : Sparse.Place} {before after : Sparse.State}
    (kept : Keeps p before after) (permit : StablePermit p before) : StablePermit p after := by
  obtain ⟨old, atHeap⟩ := permit.allocated
  obtain ⟨tree, atTree, write⟩ := permit.fixedTree
  refine ⟨⟨permit.size, ⟨old, kept.heap.trans atHeap⟩, ⟨tree, kept.tree.trans atTree, ?_⟩⟩, ?_⟩
  · rw [write_calls (permit.unprotected tree atTree) after.calls before.calls]
    exact write
  · intro tree' found
    exact permit.unprotected tree' (kept.tree.symm.trans found)

theorem keeps_callee {m : Model} {p : Sparse.Place} {t s t' s' : Sparse.State}
    (policy : Policy m p) (effect : Callee.Effect m.allowed t s t' s') :
    Keeps p t t' ∧ Keeps p s s' := by
  cases effect with
  | pure => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | @write q _ _ allowed =>
    have ne : p.location ≠ q.location :=
      fun h => policy.callees q allowed (congrArg Prod.fst h)
    exact ⟨⟨by simp [overwrite, ne], rfl⟩, ⟨by simp [overwrite, ne], rfl⟩⟩

theorem keeps_free {p : Sparse.Place} {s : Sparse.State} {loc : Location}
    (disjoint : p.location.1 ≠ loc.1) : Keeps p s (freeCell s loc) := by
  have ne : p.location ≠ loc := fun h => disjoint (congrArg Prod.fst h)
  exact ⟨by simp [freeCell, ne], by simp [freeCell, disjoint]⟩

theorem keeps_store {p q : Sparse.Place} {s : Sparse.State} {value : Sparse.Scalar}
    {tree : Sparse.Tree} (disjoint : p.location.1 ≠ q.location.1) :
    Keeps p s { overwrite s q.location value with blocks := replaceBlock s.blocks q.location.1 tree } := by
  have ne : p.location ≠ q.location := fun h => disjoint (congrArg Prod.fst h)
  exact ⟨by simp [overwrite, ne], by simp [replaceBlock, disjoint]⟩

theorem keeps_trans {p : Sparse.Place} {a b c : Sparse.State}
    (first : Keeps p a b) (second : Keeps p b c) : Keeps p a c :=
  ⟨second.heap.trans first.heap, second.tree.trans first.tree⟩

theorem keeps_activation {m : Model} {p : Sparse.Place} {program : OpenCall.Program}
    {s s' : Sparse.State} {e : Source.Expr} {next : Thread} (sep : Separate m p)
    (step : Activation.TraceStep program m.cell m.loc s e next s') :
    Keeps p s s' := by
  obtain ⟨_, heap, tree, _⟩ := Trace.run (.integer 0) sep.pointerBlock sep.protectedBlock
    (.cons step .refl)
  exact ⟨heap, tree⟩

private theorem no_snapshot {tree : Sparse.Tree}
    (unprotected : ∀ item ∈ tree, item.info.protector = none) (off : Int) (call : CallId) :
    Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call = [] := by
  induction tree with
  | nil => rfl
  | cons item rest ih =>
    have none := unprotected item (by simp)
    have tail := ih (fun node mem => unprotected node (by simp [mem]))
    simpa [Tree.protectorEndAccesses, Sparse.Item.project, none] using tail

private theorem empty_patches {tree : Sparse.Tree} {calls : List CallId} {call : CallId}
    (unprotected : ∀ item ∈ tree, item.info.protector = none) (offsets : List Int) :
    offsets.mapM (fun off =>
      (endByte (tree.map (Sparse.Item.project off)) calls call).map (off, ·)) =
      some (offsets.map fun off => (off, none)) := by
  induction offsets with
  | nil => rfl
  | cons off rest ih =>
    rw [List.mapM_cons, ih]
    simp [endByte, no_snapshot unprotected off call]

private theorem empty_lookup (offsets : List Int) (off : Int) :
    ((offsets.map fun k => (k, (none : Option Tree))).lookup off).join = none := by
  induction offsets with
  | nil => rfl
  | cons k rest ih =>
    by_cases eq : off = k
    · simp [eq]
    · have no : (off == k) = false := by simpa using eq
      simpa [List.lookup, no] using ih

private theorem endTree_unprotected {tree : Sparse.Tree} {calls : List CallId} {call : CallId}
    (unprotected : ∀ item ∈ tree, item.info.protector = none) (offsets : List Int) :
    endTree tree calls call offsets = some tree := by
  unfold endTree
  rw [empty_patches unprotected]
  have unchanged : tree.mapIdx (fun _ item => item) = tree := by
    apply List.ext_getElem?
    intro i
    cases h : tree[i]? <;> simp [List.getElem?_mapIdx, h]
  simpa [empty_lookup] using congrArg some unchanged

private theorem fixed_patch {Value : Type} {keys : List Block} {b : Block}
    {f : Block → Option Value} {patches : List (Block × Value)} {old : Value}
    (atKey : f b = some old) (gather : keys.mapM (fun k => (f k).map (k, ·)) = some patches) :
    (patches.lookup b).getD old = old := by
  induction keys generalizing patches with
  | nil =>
    have none : patches = [] := by simpa using gather.symm
    subst patches
    rfl
  | cons k rest ih =>
    cases first : f k with
    | none => simp [List.mapM_cons, first] at gather
    | some head =>
      cases tail : rest.mapM (fun k => (f k).map (k, ·)) with
      | none => simp [List.mapM_cons, first, tail] at gather
      | some out =>
        have same : (k, head) :: out = patches := by
          simpa [List.mapM_cons, first, tail] using gather
        subst patches
        by_cases eq : b = k
        · subst k
          simp [first] at atKey
          simp [List.lookup, atKey]
        · have no : (b == k) = false := by simpa using eq
          simpa [List.lookup, no] using ih tail

private theorem end_block {p : Sparse.Place} {s : Sparse.State} {call : CallId}
    {plan : ProtectorEnd.EndPlan} {updated : Sparse.Blocks} (unprotected : Unprotected p s)
    (access : accessAll s.blocks s.calls call plan = some updated) :
    updated p.location.1 = s.blocks p.location.1 := by
  have atBlock :
      endBlock (s.blocks p.location.1) s.calls call (plan.offsets p.location.1) =
        some (s.blocks p.location.1) := by
    cases found : s.blocks p.location.1 with
    | none => rfl
    | some tree =>
      simpa [endBlock, found] using endTree_unprotected (calls := s.calls) (call := call)
        (unprotected tree found) (plan.offsets p.location.1)
  unfold accessAll at access
  cases gather : plan.blocks.mapM (fun b =>
      (endBlock (s.blocks b) s.calls call (plan.offsets b)).map (b, ·)) with
  | none => simp [gather] at access
  | some patches =>
    have exactMap : (fun b => (patches.lookup b).getD (s.blocks b)) = updated := by
      simpa [gather] using access
    rw [← exactMap]
    exact fixed_patch atBlock gather

theorem keeps_exit {p : Sparse.Place} {s s' : Sparse.State} {call : CallId} {next : Thread}
    (unprotected : Unprotected p s) (step : Example18.Step s (exit call) next s') :
    Keeps p s s' := by
  obtain ⟨_, _, _, _, _, access, rfl⟩ := step_exit_iff.mp step
  exact ⟨rfl, end_block unprotected access⟩

theorem keeps_exit_run {p : Sparse.Place} {s s' : Sparse.State} {call : CallId} {next : Thread}
    (unprotected : Unprotected p s)
    (run : Concurrent.LocalSteps Example18.Step 1 (.inl (exit call)) s next s') :
    Keeps p s s' := by
  cases run with
  | cons edge tail =>
    cases tail
    exact keeps_exit unprotected edge

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
