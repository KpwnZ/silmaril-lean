module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
open OpenCall (Program ScalarRel FramedState seq)
open ProtectedWrite ProtectorEnd

theorem foreign_write {rel : Relation} (foreign : rel.isLocal = false)
    (active : Bool) (old : LazyPermission) :
    applyAccessPerm .write rel active old =
      if active && old.init == .initialized then none else
        some ⟨old.init, if !active && old.permission == .reservedIM then .reservedIM else .disabled⟩ := by
  obtain ⟨init, permission⟩ := old
  cases init <;> cases permission <;> cases active <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign]

theorem write_blocked {tree : Sparse.Tree} {calls : List CallId} {loc : Location}
    {via : Sparse.NumericTag} {writer cousin : Sparse.Item}
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false)
    (initialized : (cousin.effective loc.2).init = .initialized)
    (live : protectorActive calls cousin.info.protector = true) :
    ProtectedWrite.write tree calls ⟨loc, via, 1⟩ = none := by
  have fail : writeAt calls writer.info.path cousin loc.2 = none := by
    simp [writeAt, foreign_write foreign, initialized, live]
  have bad : writeItem calls writer.info.path [loc.2] cousin = none := by
    simp [writeItem, fail]
  have mapFails (items : Sparse.Tree) (contains : cousin ∈ items) :
      items.mapM (writeItem calls writer.info.path [loc.2]) = none := by
    induction items with
    | nil => cases contains
    | cons item rest ih =>
      rcases List.mem_cons.mp contains with rfl | inRest
      · simp [List.mapM_cons, bad]
      · rw [List.mapM_cons, ih inRest]
        cases writeItem calls writer.info.path [loc.2] item <;> rfl
  simpa [ProtectedWrite.write, found, Sparse.Place.offsets, List.range_succ] using mapFails tree member


private theorem numeric_unique {items : Sparse.Tree}
    (nd : (items.map (fun i : Sparse.Item => i.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ items) (hb : b ∈ items) (same : a.info.tag = b.info.tag) : a = b := by
  induction items with
  | nil => cases ha
  | cons head tail ih =>
    have ⟨absent, tailNd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · apply (absent ?_).elim
      change a.info.tag ∈ tail.map (fun i : Sparse.Item => i.info.tag)
      rw [same]
      exact List.mem_map_of_mem hbTail
    · apply (absent ?_).elim
      change b.info.tag ∈ tail.map (fun i : Sparse.Item => i.info.tag)
      rw [← same]
      exact List.mem_map_of_mem haTail
    · exact ih tailNd haTail hbTail

private theorem lookup_nodup {s : Sparse.State} {loc : Location} {items : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some items) :
    (items.map (fun i : Sparse.Item => i.info.tag)).Nodup := by
  have look : s.blocks.layout loc.1 = some (items.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, tree]
  simpa [List.map_map, Function.comp_def] using (wf.metadata.treeValid _ _ look).2.1

private theorem cousin_no_ancestor {item : Sparse.Item} {root via : Sparse.NumericTag}
    (cousin : accessRelation item.info.path [root, via] = .cousin) :
    ¬ item.info.path <+: [root, via] := by
  intro pref
  by_cases same : item.info.path = [root, via] <;> simp [accessRelation, same, pref] at cousin

private theorem disabled_entry {calls : List CallId} {tag : Tag} {off : Int} {item : Sparse.Item}
    (safe : DisabledCousinAt calls tag off item) :
    (item.effective off).permission = .disabled ∧ ¬ Source.activeOrProtectedInit calls item off := by
  obtain ⟨_, init, entry, safe⟩ := safe
  refine ⟨by simp [Sparse.Item.effective, entry], ?_⟩
  rcases safe with rfl | inactive <;> simp [Source.activeOrProtectedInit, Sparse.Item.effective, *]

private theorem stable_write {calls : List CallId} {tag : Tag} {off : Int} {item : Sparse.Item}
    (safe : DisabledCousinAt calls tag off item) :
    writeItem calls tag [off] item = some item := by
  obtain ⟨cousin, init, entry, safe⟩ := safe
  have access : writeAt calls tag item off = some ⟨init, .disabled⟩ := by
    rw [writeAt, foreign_write (by simp [cousin, Relation.isLocal])]
    rcases safe with rfl | inactive <;> simp [Sparse.Item.effective, *]
  rw [write_one access]
  congr 2
  funext k
  by_cases h : k = off <;> simp [h, entry]

private theorem alias_tag {aliases : Sparse.Tree} {call : CallId} {root via : Sparse.NumericTag}
    {re we : Sparse.Entries}
    (nd : ((rootItem root re :: retagItem root via call we :: aliases).map (fun i : Sparse.Item => i.info.tag)).Nodup) :
    root ≠ via ∧ ∀ item ∈ aliases, item.info.tag ≠ via := by
  have outer := List.nodup_cons.mp nd
  have inner := List.nodup_cons.mp outer.2
  exact ⟨fun eq => outer.1 (by simp [rootInfo, retagInfo, eq]),
    fun item mem eq => inner.1 (by
      have mapped : item.info.tag ∈ aliases.map (fun i : Sparse.Item => i.info.tag) :=
        List.mem_map_of_mem mem
      change item.info.tag = via at eq
      rw [eq] at mapped
      exact mapped)⟩

private theorem stable_aliases_map {aliases : Sparse.Tree} {via : Sparse.NumericTag} {off : Int}
    (tags : ∀ item ∈ aliases, item.info.tag ≠ via) :
    aliases.map (activateItem via off) = aliases := by
  induction aliases with
  | nil => rfl
  | cons head rest ih =>
    simp [activateItem, tags head (by simp), ih (fun i mem => tags i (List.mem_cons_of_mem _ mem))]

theorem aliased_write {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (safe : ∀ item ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 item) :
    write (rootItem root re :: retagItem root via call we :: aliases) s.calls ⟨loc, via, 1⟩ =
      some (rootItem root re :: activateItem via loc.2 (retagItem root via call we) :: aliases) := by
  let a := rootItem root re
  let b := retagItem root via call we
  have ⟨ne, _⟩ := alias_tag (lookup_nodup wf tree)
  have core : [a, b].mapM (writeItem s.calls [root, via] [loc.2]) =
      some [a, activateItem via loc.2 b] := by
    have step := write_activation (s := s) (call := call) ne r w
    simpa [ProtectedWrite.write, a, b, rootInfo, retagInfo, ne, one_offsets, Sparse.ItemInfo.path,
      root_stays ne] using step
  have replay (items : Sparse.Tree) (part : items ⊆ aliases) :
      items.mapM (writeItem s.calls [root, via] [loc.2]) = some items := by
    induction items with
    | nil => rfl
    | cons head tail ih =>
      rw [List.mapM_cons, stable_write (safe head (part List.mem_cons_self)),
        ih (fun _ mem => part (List.mem_cons_of_mem _ mem))]
      rfl
  change write ([a, b] ++ aliases) s.calls ⟨loc, via, 1⟩ = _
  have find : ([a, b] ++ aliases).find? (fun item => item.info.tag == via) = some b := by
    simp [a, b, rootInfo, retagInfo, ne]
  unfold ProtectedWrite.write
  rw [find, one_offsets]
  change List.mapM (writeItem s.calls [root, via] [loc.2]) ([a, b] ++ aliases) = _
  rw [List.mapM_append, core, replay aliases (fun _ h => h)]
  rfl


private theorem split_items {r w item : Sparse.Item} {aliases : Sparse.Tree}
    (mem : item ∈ r :: w :: aliases) : item ∈ [r, w] ∨ item ∈ aliases :=
  List.mem_append.mp mem

private theorem reserved_entries {t s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {scalarRel : ScalarRel} {cell : Sparse.Place} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {rS wS rT wT : Sparse.Entries} {aliasesS aliasesT : Sparse.Tree}
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t) (allocated : (s.heap loc).isSome = true)
    (sTree : s.blocks loc.1 = some (rootItem root rS :: retagItem root via call wS :: aliasesS))
    (tTree : t.blocks loc.1 = some (rootItem root rT :: retagItem root via call wT :: aliasesT))
    (safe : ∀ i ∈ aliasesS, DisabledCousinAt s.calls [root, via] loc.2 i) :
    rS loc.2 = some ⟨.initialized, .active⟩ ∧ wS loc.2 = some ⟨.initialized, .reserved false⟩ ∧
    rT loc.2 = some ⟨.initialized, .active⟩ ∧ wT loc.2 = some ⟨.initialized, .reserved false⟩ := by
  let rs := rootItem root rS
  let ws := retagItem root via call wS
  let rt := rootItem root rT
  let wt := retagItem root via call wT
  have rEntry : rS loc.2 = some ⟨.initialized, .active⟩ :=
    root_entry_of_heap (framed.wf.roots _ _ sTree rs (by simp [rs]) rfl) allocated
  have tEntry : rT loc.2 = some ⟨.initialized, .active⟩ :=
    root_entry_of_heap (wfT.roots _ _ tTree rt (by simp [rt]) rfl)
      ((framed.related.heapDomain loc).symm.trans allocated)
  have wEntry : wS loc.2 = some ⟨.initialized, .reserved false⟩ := by
    obtain ⟨tree, i, lookup, mem, path, _, entry⟩ := framed.frame.protectedEntry
    rw [sTree] at lookup
    cases lookup
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [rootInfo, Sparse.ItemInfo.path] at path
    rcases List.mem_cons.mp mem with rfl | mem
    · exact effective_of_initialized entry
    · exact (cousin_no_ancestor (safe i mem).1 (path ▸ List.prefix_rfl)).elim
  let project := Sparse.Item.project loc.2
  let left := (rs :: ws :: aliasesS).map project
  let right := (rt :: wt :: aliasesT).map project
  have rel : TreeEqual s.calls .forwards left right := by
    have h := framed.related.blocks loc.1
    rw [sTree, tTree] at h
    exact h loc.2
  have live : protectorActive s.calls (some ⟨call, .strong⟩) = true := by
    have h : call ∈ s.calls := framed.related.calls ▸ framed.related.live call _ framed.frame.token
    simpa [protectorActive] using h
  have noDisabled (witness : Tag) : ¬ DisabledInPractice s.calls left [root, via] witness := by
    rintro ⟨node, mem, eq, ancestor, h⟩
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, rs, Sparse.Item.project, Sparse.Item.effective, rEntry] at h
      cases h
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, ws, Sparse.Item.project, Sparse.Item.effective, wEntry] at h
      cases h
    · exact cousin_no_ancestor (safe item member).1 (by simpa [← eq, project, Sparse.Item.project] using ancestor)
  have notFrozen (witness : Tag) : ¬ FrozenInPractice left [root, via] witness := by
    rintro ⟨node, mem, eq, ancestor, h⟩
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, rs, Sparse.Item.project, Sparse.Item.effective, rEntry] at h
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, ws, Sparse.Item.project, Sparse.Item.effective, wEntry] at h
    · exact cousin_no_ancestor (safe item member).1 (by simpa [← eq, project, Sparse.Item.project] using ancestor)
  have notConflicted : ¬ PseudoConflicted s.calls left [root, via] false := by
    intro bad
    cases bad with
    | cousin node mem relation _ nondisabled _ =>
      obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp member with rfl | member
      · simp [project, rs, Sparse.Item.project, Sparse.ItemInfo.path, rootInfo, root_rel] at relation
      rcases List.mem_cons.mp member with rfl | member
      · simp [project, ws, Sparse.Item.project, Sparse.ItemInfo.path, retagInfo, accessRelation] at relation
      · exact nondisabled (disabled_entry (safe item member)).1
  have writer := (rel.permissions (project ws) (by simp [left]) (project wt) (by simp [right]) rfl).2
  have permission : PermEqUpTo s.calls left right [root, via] (some ⟨call, .strong⟩) .forwards
      ⟨.initialized, .reserved false⟩ (wt.effective loc.2) := by
    simpa [project, Sparse.Item.project, Sparse.Item.effective, Sparse.ItemInfo.path, retagInfo, ws, wEntry] using writer
  refine ⟨rEntry, wEntry, tEntry, effective_of_initialized (item := wt) ?_⟩
  generalize wt.effective loc.2 = value at permission ⊢
  cases permission with
  | refl => rfl
  | pseudo _ _ h _ => exact (notConflicted h).elim
  | postProtector _ _ _ inactive => simp [live] at inactive
  | disabledParent witness h _ _ => exact (noDisabled witness h).elim
  | frozenParent witness _ _ _ h => exact (notFrozen witness h).elim
  | directional _ h => cases h

private theorem map_at {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {aliases : Sparse.Tree} {off : Int} (neq : ∀ i ∈ aliases, i.info.tag ≠ via) (distinct : root ≠ via) :
    (rootItem root re :: retagItem root via call we :: aliases).map (activateItem via off) =
      rootItem root re :: activateItem via off (retagItem root via call we) :: aliases := by
  simp [root_stays distinct, stable_aliases_map neq]

private theorem alias_unchanged {item : Sparse.Item} {via : Sparse.NumericTag} (off : Int)
    (neq : item.info.tag ≠ via) : activateItem via off item = item := by
  simp [activateItem, neq]

private theorem keeps_init_all {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {aliases : Sparse.Tree} {off : Int} (distinct : root ≠ via)
    (neq : ∀ i ∈ aliases, i.info.tag ≠ via) (w : we off = some ⟨.initialized, .reserved false⟩)
    {item : Sparse.Item} (member : item ∈ rootItem root re :: retagItem root via call we :: aliases) (k : Int) :
    ((activateItem via off item).effective k).init = (item.effective k).init := by
  rcases split_items member with head | tail
  · exact keeps_init distinct w head k
  · rw [alias_unchanged off (neq _ tail)]

private theorem alias_wf {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {aliases : Sparse.Tree} {v : Int}
    (wf : Source.StateWF s) (allocated : (s.heap loc).isSome = true)
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (safe : ∀ item ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 item) :
    Source.StateWF (activatedState s loc via v) := by
  let next := activatedState s loc via v
  let nodes := rootItem root re :: retagItem root via call we :: aliases
  let a := rootItem root re
  let b := retagItem root via call we
  let update := activateItem via loc.2
  have tags := lookup_nodup wf tree
  have ⟨distinct, neq⟩ := alias_tag tags
  have absent (l : Location) : next.heap l = none ↔ s.heap l = none := by
    have h := domain s loc via v allocated l
    change (next.heap l).isSome = (s.heap l).isSome at h
    simp only [← Option.not_isSome_iff_eq_none, h]
  have rootHeap (k : Block) (item : Sparse.Item) (old : Source.rootHeap s k item) :
      Source.rootHeap next k item := by
    intro off
    have h := old off
    generalize item.entries off = entry at h ⊢
    cases entry with
    | none => exact (absent _).mpr h
    | some p =>
      obtain ⟨init, perm⟩ := p
      cases init <;> cases perm <;> first
        | exact h
        | exact (absent _).mpr h
        | exact (mt (absent _).mp h)
  have parentOld {p c : Sparse.Item} (mp : p ∈ nodes) (mc : c ∈ nodes)
      (parent : Source.childOrSelf (update p) (update c)) : Source.childOrSelf p c := by
    rcases parent with equal | ancestor
    · have same := congrArg (fun i : Sparse.Item => i.info.tag) equal
      exact Or.inl (numeric_unique tags mp mc (by simpa only [update, activate_info] using same))
    · exact Or.inr (by simpa only [update, activate_info] using ancestor)
  have parentHead {p c : Sparse.Item} (mp : p ∈ nodes) (mc : c ∈ [a, b])
      (parent : Source.childOrSelf p c) : p ∈ [a, b] := by
    rcases parent with rfl | ancestor
    · exact mc
    · rcases List.mem_cons.mp mc with rfl | h
      · simp [a, rootInfo] at ancestor
      · have eq : c = b := List.mem_singleton.mp h
        subst c
        have same : p.info.tag = a.info.tag := by simpa [a, b, rootInfo, retagInfo] using ancestor
        rw [numeric_unique tags mp (by simp [a]) same]
        simp
  have aliasAt (i : Sparse.Item) (mem : i ∈ aliases) : update i = i :=
    alias_unchanged _ (neq i mem)
  have activeHead {i : Sparse.Item} (mi : i ∈ nodes)
      (active : ((update i).effective loc.2).permission = .active) : i ∈ [a, b] := by
    rcases split_items mi with head | tail
    · exact head
    · rw [aliasAt i tail, (disabled_entry (safe i tail)).1] at active
      cases active
  refine {
    metadata := ?_
    items := ?_
    roots := ?_
    moreInit := ?_
    moreActive := ?_
    protectedParents := ?_
    noActiveCousins := ?_ }
  · change Sparse.MetadataValid next.blocks.layout next.heap s.calls s.nextTag s.nextCall
    rw [show next.blocks.layout = s.blocks.layout from activate_layout s loc via v]
    obtain ⟨keys, covers⟩ := wf.metadata.heapFinite
    exact { wf.metadata with
      heapFinite := ⟨keys, fun l h => covers l (mt (absent l).mpr h)⟩
      sameBlocks := fun k => (wf.metadata.sameBlocks k).trans
        (exists_congr fun off => not_congr (absent (k, off)).symm) }
  · intro k out h item mem
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨prior, member, rfl⟩ := List.mem_map.mp mem
      have valid := wf.items _ _ tree prior member
      rcases List.mem_cons.mp member with rfl | member
      · rwa [root_stays distinct]
      rcases List.mem_cons.mp member with rfl | member
      · exact updated_valid valid
      · rwa [alias_unchanged _ (neq _ member)]
    · exact wf.items _ _ old item mem
  · intro k out h item mem anc
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨prior, member, rfl⟩ := List.mem_map.mp mem
      rw [activate_info] at anc
      have oldRoot := wf.roots _ _ tree prior member anc
      rcases List.mem_cons.mp member with rfl | member
      · rw [root_stays distinct]
        exact rootHeap _ _ oldRoot
      rcases List.mem_cons.mp member with rfl | member
      · simp [retagInfo] at anc
      · rw [alias_unchanged _ (neq _ member)]
        exact rootHeap _ _ oldRoot
    · exact rootHeap _ _ (wf.roots _ _ old item mem anc)
  · intro k out h p mp c mc parent off initialized
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [keeps_init_all distinct neq w hc off] at initialized
      rw [keeps_init_all distinct neq w hp off]
      exact wf.moreInit _ _ tree p hp c hc (parentOld hp hc parent) _ initialized
    · exact wf.moreInit _ _ old p mp c mc parent _ initialized
  · intro k out h p mp c mc parent off active
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      have prior := parentOld hp hc parent
      by_cases here : off = loc.2
      · subst off
        rw [after_entry distinct r (parentHead hp (activeHead hc active) prior)]
      · rw [activate_at_other via c here] at active
        rw [activate_at_other via p here]
        exact wf.moreActive _ _ tree p hp c hc prior _ active
    · exact wf.moreActive _ _ old p mp c mc parent _ active
  · intro k out h p mp c mc parent off initialized live
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [keeps_init_all distinct neq w hc off] at initialized
      rw [activate_info] at live
      have prior := wf.protectedParents _ _ tree p hp c hc (parentOld hp hc parent) off initialized live
      by_cases here : off = loc.2
      · subst off
        rcases split_items hp with head | tail
        · simp [after_entry distinct r head]
        · rwa [alias_unchanged _ (neq _ tail)]
      · rwa [activate_at_other via p here]
    · exact wf.protectedParents _ _ old p mp c mc parent _ initialized live
  · intro k out h p mp c mc cousin off init active
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [activate_info, activate_info] at cousin
      by_cases here : off = loc.2
      · subst off
        have hcHead := activeHead hc active
        rcases split_items hp with head | tail
        · exact pair_paths head hcHead cousin
        · rw [alias_unchanged _ (neq _ tail)] at init
          exact (disabled_entry (safe p tail)).2 init
      · unfold Source.activeOrProtectedInit at init
        rw [activate_info, activate_at_other via p here] at init
        rw [activate_at_other via c here] at active
        exact wf.noActiveCousins _ _ tree p hp c hc cousin off init active
    · exact wf.noActiveCousins _ _ old p mp c mc cousin off init active


private theorem not_head {i : Sparse.Item} {root via : Sparse.NumericTag}
    (cousin : accessRelation i.info.path [root, via] = .cousin) :
    i.info.path ≠ [root] ∧ i.info.path ≠ [root, via] := by
  constructor <;> intro eq
  · rw [eq, root_rel] at cousin
    cases cousin
  · simp [eq, accessRelation] at cousin

private theorem active_blocks {s t : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {rS wS rT wT : Sparse.Entries} {aliasesS aliasesT : Sparse.Tree}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (sTree : s.blocks loc.1 = some (rootItem root rS :: retagItem root via call wS :: aliasesS))
    (tTree : t.blocks loc.1 = some (rootItem root rT :: retagItem root via call wT :: aliasesT))
    (rSrc : rS loc.2 = some ⟨.initialized, .active⟩) (wSrc : wS loc.2 = some ⟨.initialized, .reserved false⟩)
    (rTgt : rT loc.2 = some ⟨.initialized, .active⟩) (wTgt : wT loc.2 = some ⟨.initialized, .reserved false⟩)
    (tagsS : ((rootItem root rS :: retagItem root via call wS :: aliasesS).map
      (fun i : Sparse.Item => i.info.tag)).Nodup)
    (tagsT : ((rootItem root rT :: retagItem root via call wT :: aliasesT).map
      (fun i : Sparse.Item => i.info.tag)).Nodup)
    (safeS : ∀ i ∈ aliasesS, DisabledCousinAt s.calls [root, via] loc.2 i)
    (safeT : ∀ i ∈ aliasesT, DisabledCousinAt t.calls [root, via] loc.2 i) :
    BlocksEqual s.calls (activatedState s loc via 10).blocks (activatedState t loc via 0).blocks := by
  let update := activateItem via loc.2
  have pointwise {calls : List CallId} {re we : Sparse.Entries} {tail : Sparse.Tree}
      (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
      (tags : ((rootItem root re :: retagItem root via call we :: tail).map
        (fun i : Sparse.Item => i.info.tag)).Nodup)
      (safe : ∀ i ∈ tail, DisabledCousinAt calls [root, via] loc.2 i)
      {i : Sparse.Item} (mem : i ∈ rootItem root re :: retagItem root via call we :: tail) :
      (update i).effective loc.2 = ⟨(i.effective loc.2).init,
        if i.info.path = [root] ∨ i.info.path = [root, via] then .active else .disabled⟩ := by
    have ⟨diff, neq⟩ := alias_tag tags
    have hi := keeps_init_all diff neq w mem loc.2
    change ((update i).effective loc.2).init = _ at hi
    rcases split_items mem with head | rest
    · rw [show (update i).effective loc.2 = _ from after_entry diff r head] at hi ⊢
      rcases List.mem_cons.mp head with rfl | last
      · simp [← hi, Sparse.ItemInfo.path, rootInfo]
      · obtain rfl := List.mem_singleton.mp last
        simp [← hi, Sparse.ItemInfo.path, retagInfo]
    · obtain ⟨noRoot, noWriter⟩ := not_head (safe i rest).1
      rw [show update i = i from alias_unchanged _ (neq i rest)]
      simp only [noRoot, noWriter, or_self, ↓reduceIte]
      cases h : i.effective loc.2 with
      | mk init permission =>
        have p := (disabled_entry (safe i rest)).1
        simp [h] at p
        simp [p]
  intro block
  by_cases here : block = loc.1
  · subst block
    rw [changed_block rfl sTree, changed_block rfl tTree]
    have prior := related loc.1
    rw [sTree, tTree] at prior
    intro off
    by_cases onByte : off = loc.2
    · subst off
      have old := prior loc.2
      refine ⟨?_, ?_⟩
      · simpa only [List.map_map, Function.comp_def, Sparse.Item.project, activate_info] using old.metadata
      · intro a ma b mb tagEq
        simp only [List.map_map, Function.comp_def] at ma mb
        obtain ⟨i, mi, rfl⟩ := List.mem_map.mp ma
        obtain ⟨j, mj, rfl⟩ := List.mem_map.mp mb
        change (update i).info.path = (update j).info.path at tagEq
        simp only [update, activate_info] at tagEq
        have rel := old.permissions (i.project loc.2) (List.mem_map_of_mem mi)
          (j.project loc.2) (List.mem_map_of_mem mj) tagEq
        have sameInit : (i.effective loc.2).init = (j.effective loc.2).init := init_of_related rel.2
        have eq : (update i).effective loc.2 = (update j).effective loc.2 := by
          rw [pointwise rSrc wSrc tagsS safeS mi, pointwise rTgt wTgt tagsT safeT mj, sameInit, tagEq]
        refine ⟨by simpa only [Sparse.Item.project, update, activate_info] using rel.1, ?_⟩
        change PermEqUpTo _ _ _ _ _ _ (update i |>.effective loc.2) (update j |>.effective loc.2)
        rw [eq]
        exact .refl _
    · have project (items : Sparse.Tree) :
          (items.map update).map (Sparse.Item.project off) = items.map (Sparse.Item.project off) := by
        simp only [List.map_map, Function.comp_def, Sparse.Item.project, update, activate_info,
          activate_at_other via _ onByte]
        rfl
      rw [project, project]
      exact prior off
  · rw [other_block s loc via 10 here, other_block t loc via 0 here]
    exact related block

private theorem alias_frame {t s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {loc : Location} {cell : Sparse.Place} {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (old : OpenCall.Frame view owners call [root, via] cell.location loc (.reserved false) t s)
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (distinct : root ≠ via) (neq : ∀ i ∈ aliases, i.info.tag ≠ via)
    (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (separate : cell.location.1 ≠ loc.1) :
    OpenCall.Frame (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) := by
  have different : cell.location ≠ loc := fun h => separate (congrArg Prod.fst h)
  refine ⟨old.token, old.localCell,
    by simpa [activatedState, OpenCall.overwrite, different] using old.targetPointer,
    by simpa [activatedState, OpenCall.overwrite, different] using old.sourcePointer,
    fun _ => Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨_, activateItem via loc.2 (retagItem root via call we), changed_block rfl tree,
      List.mem_map_of_mem (by simp), ?_, ?_, writer_active _ _ _ _ _⟩
    · rw [activate_info]
      rfl
    · rw [activate_info]
      rfl
  · intro block out found item mem off protects initialized
    rcases other_tree tree found with ⟨rfl, rfl⟩ | ⟨_, before⟩
    · obtain ⟨origin, member, rfl⟩ := List.mem_map.mp mem
      rw [activate_info] at protects ⊢
      rw [keeps_init_all distinct neq w member off] at initialized
      exact old.footprint _ _ tree origin member off protects initialized
    · exact old.footprint block out before item mem off protects initialized

private theorem alias_owned {s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {loc : Location} {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (safe : ∀ i ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 i)
    (neq : ∀ i ∈ aliases, i.info.tag ≠ via)
    (token : owners call = some [([root, via], loc)]) :
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc := by
  refine ⟨by simp [activatedState, OpenCall.overwrite], Or.inl ⟨rfl, rfl⟩, token, ?_, ?_⟩
  · intro out found item mem child
    rw [changed_block rfl tree] at found
    cases found
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp mem
    rw [activate_info] at child
    rcases split_items member with head | tail
    · rcases List.mem_cons.mp head with rfl | last
      · simp [rootInfo, Sparse.ItemInfo.path, root_rel] at child
      · obtain rfl := List.mem_singleton.mp last
        simp [retagInfo, Sparse.ItemInfo.path, accessRelation] at child
    · rw [(safe origin tail).1] at child
      cases child
  · intro out found item mem cousin
    rw [changed_block rfl tree] at found
    cases found
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp mem
    rw [activate_info] at cousin
    rcases split_items member with head | tail
    · exact (pair_paths head (List.mem_cons_of_mem _ List.mem_cons_self) cousin).elim
    · rw [alias_unchanged _ (neq _ tail)]
      exact Or.inr (Or.inl (disabled_entry (safe _ tail)).1)

theorem activate_after_f_with_aliases {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t) (site : AliasedSite cell loc root via call t s) :
    Concurrent.LocalSteps (TraceStep programT cell loc) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (TraceStep programS cell loc) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    Source.StateWF (activatedState t loc via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) := by
  obtain ⟨_, _, _, st, safeS⟩ := site.sourceTree
  obtain ⟨_, _, _, tt, safeT⟩ := site.targetTree
  have tagsS := lookup_nodup framed.wf st
  have tagsT := lookup_nodup wfT tt
  obtain ⟨ne, neqS⟩ := alias_tag tagsS
  obtain ⟨neT, neqT⟩ := alias_tag tagsT
  obtain ⟨rS, wS, rT, wT⟩ := reserved_entries framed wfT site.allocated st tt safeS
  have tAllocated := (framed.related.heapDomain loc).symm.trans site.allocated
  obtain ⟨readT, readS⟩ := local_reads framed.related framed.wf site.size site.cleanup
  have accessT := aliased_write wfT tt rT wT safeT
  have accessS := aliased_write framed.wf st rS wS safeS
  rw [← map_at neqT neT] at accessT
  rw [← map_at neqS ne] at accessS
  have loadT := framed_load (program := programT) site.size framed.frame.targetPointer readT
    (checked_write_then_let tt accessT tAllocated (v := 0)
      (rest := seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true)))
  have loadS := framed_load (program := programS) site.size framed.frame.sourcePointer readS
    (checked_write_then_let st accessS site.allocated (v := 10)
      (rest := seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false)))
  have relation := activation_related framed.related site.allocated framed.frame.token
    (active_blocks framed.related.blocks st tt rS wS rT wT tagsS tagsT safeS safeT)
  have wf := alias_wf (v := 10) framed.wf site.allocated st rS wS safeS
  have frame := alias_frame framed.frame st ne neqS wS site.cleanup.separate
  have owned := alias_owned (view := view) st safeS neqS framed.frame.token
  have cleanup := cleanup_transport site.cleanup (domain t loc via 0 tAllocated)
    (domain s loc via 10 site.allocated) (other_block t loc via 0 site.cleanup.separate)
    (other_block s loc via 10 site.cleanup.separate)
  exact ⟨loadT, loadS, ⟨relation, wf, frame⟩, alias_wf wfT tAllocated tt rT wT safeT,
    owned, cleanup, by simp [activatedState, OpenCall.overwrite]⟩

private def RuntimeHead (program : Program) : Source.HeadRelation :=
  fun e s e' s' fs => OpenCall.Head program e s e' s' fs ∨
    SuffixHead e s e' s' fs ∨ LoadHead e s e' s' fs

private theorem runtime_bounds (program : Program) : Source.HeadBounds (RuntimeHead program) := by
  refine ⟨fun step => Or.inr (Or.inr (.copyBind step)), ?_⟩
  intro e s e' s' fs step
  rcases step with step | (step | step) | step
  · cases step with
    | pure rule =>
      cases rule with
      | callPS => exact Or.inr (.call _ _)
      | letPS result => exact Or.inl (.bind result)
    | write => exact Or.inr (.write _ _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ =>
      cases exp with
      | writeBS => exact Or.inr (.write _ _)
      | deallocBS => exact Or.inr (.free _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ => cases exp; exact Or.inr (.endCall _)
  · cases step with
    | copyBind copy => exact Or.inl copy
    | derefPS => exact Or.inr (.deref _ _ _)

private theorem runtime_prim {program : Program} {s s' : Sparse.State} {e : Source.Expr}
    {next : Thread} (step : Step program s e next s') :
    ∃ out, Source.PrimStep (RuntimeHead program) e s out s' [] := by
  rcases step with ⟨out, ⟨k, a, b, h, j, rule⟩, _⟩ |
    ⟨out, ⟨k, a, b, h, j, rule⟩, _⟩ | ⟨out, ⟨k, a, b, h, j, rule⟩, _⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inl rule⟩⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inl rule)⟩⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inr rule)⟩⟩

private theorem store10_access {program : Program} {s s' : Sparse.State} {p : Sparse.Place}
    {rest : Source.Expr} {next : Thread}
    (step : Step program s (seq (.write (.place p) (.val [.integer 10])) rest) next s') :
    ∃ old new, s.blocks p.location.1 = some old ∧ ProtectedWrite.write old s.calls p = some new := by
  obtain ⟨out, prim⟩ := runtime_prim step
  have running : (Expr.write (.place p) (.val [Sparse.Scalar.integer 10]) : Source.Expr).toResult = none := rfl
  obtain ⟨_, _, writeStep, _⟩ :=
    ((Source.prim_step_let_iff (runtime_bounds program) none _ rest out s s' []).mp prim).resolve_left
      (by simp [running])
  obtain ⟨frames, a, b, input, _, rule⟩ := writeStep
  have base : RuntimeHead program (.write (.place p) (.val [.integer 10])) s b s' [] := by
    rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
    · exact input ▸ rule
    · have fill : Source.fill (inner.concat frame) a = frame.fill (Source.fill inner a) := by
        rw [List.concat_eq_append]
        exact List.foldl_append
      rw [fill] at input
      have result : (Source.fill inner a).toResult ≠ none := by
        cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at input
        · rw [← input.1]
          exact nofun
        · rw [← input.2]
          exact nofun
      exact (result (Source.prim_step_result_stuck (runtime_bounds program)
        ⟨inner, a, b, rfl, rfl, rule⟩)).elim
  generalize eq : (Expr.write (.place p) (.val [Sparse.Scalar.integer 10]) : Source.Expr) = redex at base
  rcases base with base | (base | base) | base
  · cases base with
    | pure pureRule => cases pureRule <;> contradiction
    | write _ _ lookup access =>
      obtain ⟨h, _⟩ := Expr.write.inj eq
      cases h
      exact ⟨_, _, lookup, access⟩
  · cases base with
    | letPS => contradiction
    | headImpure ex _ =>
      cases ex with
      | writeBS => simp at eq
      | deallocBS => contradiction
  · cases base with
    | letPS => contradiction
    | headImpure ex _ => cases ex <;> contradiction
  · cases base with
    | copyBind copyRule => cases copyRule <;> contradiction
    | derefPS => contradiction

theorem source_after_f_blocked {program : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {via : Sparse.NumericTag}
    {root : Sparse.NumericTag} {cell : Sparse.Place} {loc : Location} {t s : Sparse.State}
    {tree : Sparse.Tree} {writer cousin : Sparse.Item} (argG : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc
      (.reserved false) t s)
    (size : cell.size = 1) (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (treeAt : s.blocks loc.1 = some tree)
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false)
    (initialized : (cousin.effective loc.2).init = .initialized)
    (live : protectorActive s.calls cousin.info.protector = true) :
    let redex := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10]))
      (seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false))
    Concurrent.LocalSteps (Step program) 2 (asThread (OpenCall.afterF cell call argG false)) s
      (.inl redex) s ∧ (∀ next s', ¬ Step program s redex next s') := by
  dsimp only
  obtain ⟨_, read⟩ := local_reads framed.related framed.wf size cleanup
  refine ⟨trace_steps (framed_load size framed.frame.sourcePointer read .refl), ?_⟩
  intro next s' step
  obtain ⟨old, new, lookup, access⟩ := store10_access step
  rw [treeAt] at lookup
  cases lookup
  rw [write_blocked found member foreign initialized live] at access
  cases access


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases
