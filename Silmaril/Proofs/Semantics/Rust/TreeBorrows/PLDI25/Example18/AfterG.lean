module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

private theorem active_entry {item : Sparse.Item} {off : Int} (valid : item.Valid)
    (active : (item.effective off).permission = .active) :
    item.entries off = some ⟨.initialized, .active⟩ := by
  cases entry : item.entries off with
  | none =>
    exact (valid.defaultValid (by simpa [Sparse.Item.effective, entry] using active)).elim
  | some p =>
    have perm : p.permission = .active := by simpa [Sparse.Item.effective, entry] using active
    have init := valid.initialized off p entry perm
    cases p
    simp_all

private theorem read_local_cell {s : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (wf : Source.StateWF s) (cell : LocalCell s loc tag) :
    s.blocks.read s.calls ⟨loc, tag, 1⟩ = some s.blocks := by
  obtain ⟨item, lookup, tagEq, unprotected, active⟩ := cell.root
  have entry := active_entry (wf.items _ _ lookup item (by simp)) active
  have readAt : item.readAt s.calls item.info.path loc.2 = some ⟨.initialized, .active⟩ := by
    simp [Sparse.Item.readAt, accessRelation, protectorActive, unprotected, Sparse.Item.effective,
      entry, applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  have readItem : item.read s.calls item.info.path [loc.2] = some item := by
    have entries : (fun off => if off = loc.2 then item.readAt s.calls item.info.path off
        else item.entries off) = item.entries := by
      funext off
      by_cases eq : off = loc.2
      · simp [eq, readAt, entry]
      · simp [eq]
    simp [Sparse.Item.read, readAt, entries]
  have unchanged : (fun b => if b = loc.1 then some [item] else s.blocks b) = s.blocks := by
    funext b
    by_cases eq : b = loc.1
    · simp [eq, lookup]
    · simp [eq]
  simp [Sparse.Blocks.read, lookup, tagEq, Sparse.tagPath, Sparse.Place.offsets, List.range_succ,
    List.mapM_cons, readItem, unchanged]

private theorem frame_numeric {view : HeapletView} {owners : CallMap} {call : CallId}
    {tag : Tag} {pointerCell loc : Location} {t s : Sparse.State}
    (frame : OpenCall.Frame view owners call tag pointerCell loc .active t s) :
    tag.getLast? = some (tag.getLastD 0) := by
  obtain ⟨_, item, _, _, path, _, _⟩ := frame.protectedEntry
  rw [← path]
  simp [Sparse.ItemInfo.path]

theorem after_g_to_suffix {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {call : CallId} {tag : Tag} {pointerCell : Sparse.Place} {loc : Location}
    (framed : OpenCall.FramedState scalarRel view owners call tag pointerCell.location loc .active t s)
    (cleanup : LocalCleanup t s loc pointerCell.location pointerCell.tag)
    (size : pointerCell.size = 1) :
    Concurrent.LocalSteps AfterGStep 0 (asThread (OpenCall.afterG pointerCell call true)) t
      (.inl (freeThenExit pointerCell.location pointerCell.tag call)) t ∧
    Concurrent.LocalSteps AfterGStep 2 (asThread (OpenCall.afterG pointerCell call false)) s
      (.inl (writeThenFree loc (tag.getLastD 0) pointerCell.location pointerCell.tag call)) s ∧
    tag.getLast? = some (tag.getLastD 0) := by
  obtain ⟨cellLoc, cellTag, sz⟩ := pointerCell
  change sz = 1 at size
  subst sz
  let p : Sparse.Place := ⟨cellLoc, cellTag, 1⟩
  let rest := freeThenExit cellLoc cellTag call
  let rhs : Source.Expr := .val [.integer 0]
  let v : Sparse.Value := [.pointer loc (tag.getLastD 0)]
  let mid : Source.Expr := .letE none (.write (.deref (.val v) 1) rhs) rest
  have heapRead : Source.readMem s.heap p.location.1 p.location.2 p.size = some v := by
    rw [Source.read_mem_locations]
    simp [p, v, Sparse.Place.locations, Sparse.Place.offsets, List.range_succ,
      List.mapM_cons, framed.frame.sourcePointer]
  have borrowRead : s.blocks.read s.calls p = some s.blocks :=
    read_local_cell framed.wf cleanup.sourceCell
  have copyHead : Source.CopyBindHead (.copy (.place p)) s (.val v) s [] :=
    .copyPositive Nat.one_ne_zero heapRead borrowRead
  have copyStep : AfterGStep s (OpenCall.afterG p call false) (.inl mid) s :=
    Or.inr ⟨mid, ⟨[.deref 1, .writeL (.val [.integer 0]), .letRhs none rest], _, _, rfl, rfl,
      .copyBind copyHead⟩, rfl⟩
  have derefStep : AfterGStep s mid (.inl (writeThenFree loc (tag.getLastD 0) cellLoc cellTag call)) s :=
    Or.inr ⟨_, ⟨[.writeL (.val [.integer 0]), .letRhs none rest], _, _, rfl, rfl, .derefPS⟩, rfl⟩
  exact ⟨.refl, .cons copyStep (.cons derefStep .refl), frame_numeric framed.frame⟩

private theorem append_suffix {m n : Nat} {first mid last : Thread} {s s' s'' : Sparse.State}
    (load : Concurrent.LocalSteps AfterGStep m first s mid s')
    (suffix : Concurrent.LocalSteps SuffixStep n mid s' last s'') :
    Concurrent.LocalSteps AfterGStep (n + m) first s last s'' := by
  induction load with
  | refl =>
    induction suffix with
    | refl => exact .refl
    | cons step _ ih => exact .cons (Or.inl step) ih
  | cons step _ ih => exact .cons step (ih suffix)

theorem post_g_suffix_of_resume {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {beforeT beforeS t s : Sparse.State}
    {call : CallId} {tag : Tag} {pointerCell : Sparse.Place} {loc : Location}
    (framed : OpenCall.FramedState scalarRel view owners call tag pointerCell.location loc .active t s)
    (kept : OpenCall.PreservesCaller view owners loc beforeT beforeS t s)
    (owned : ProtectedScalar view owners beforeS call tag loc)
    (cleanup : LocalCleanup beforeT beforeS loc pointerCell.location pointerCell.tag)
    (targetZero : beforeT.heap loc = some (.integer 0))
    (size : pointerCell.size = 1) (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    Concurrent.Reducible SuffixStep t (OpenCall.afterG pointerCell call true) ∧
    ∀ {next t'}, SuffixStep t (OpenCall.afterG pointerCell call true) next t' →
      ∃ peer s', Concurrent.LocalSteps AfterGStep 5
        (asThread (OpenCall.afterG pointerCell call false)) s peer s' ∧
        SuffixRefines
          (fun t'' s'' => StateRel scalarRel ((view.free pointerCell.location).publish tag)
            ((owners.emptyPayload call).erase call) t'' s'' ∧ PublicAt scalarRel t''.heap s''.heap loc)
          [1, 1, 1] next t' peer s' := by
  obtain ⟨postOwned, postCleanup, postZero⟩ :=
    OpenCall.preserve_store_premises kept owned cleanup targetZero
  obtain ⟨_, sourceRun, numeric⟩ := after_g_to_suffix framed postCleanup size
  have targetAtFree : OpenCall.afterG pointerCell call true =
      freeThenExit pointerCell.location pointerCell.tag call := by
    cases pointerCell
    cases size
    rfl
  rw [targetAtFree]
  obtain ⟨progress, matchStep⟩ := post_g_suffix framed.related framed.wf
    (OpenCall.frame_activated framed.frame) postOwned numeric postCleanup postZero zeroRel
  refine ⟨progress, ?_⟩
  intro next t' step
  obtain ⟨peer, s', run, tail⟩ := matchStep step
  exact ⟨peer, s', append_suffix sourceRun run, tail⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG
