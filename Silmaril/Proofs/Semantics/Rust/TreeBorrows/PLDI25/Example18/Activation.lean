module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
open OpenCall (Program ScalarRel FramedState ContinuationRun PreservesCaller seq)
open ProtectedWrite ProtectorEnd

theorem includes_call (program : Program) : OpenCall.Includes (Step program) program :=
  fun _ _ _ _ run => Or.inl run

theorem after_g_to_step {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (run : AfterGStep s e next s') : Step program s e next s' :=
  Or.inr run

theorem trace_step {program : Program} {cell : Sparse.Place} {loc : Location}
    {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : TraceStep program cell loc s e next s') : Step program s e next s' := by
  obtain ⟨out, ⟨frames, head, result, input, output, rule⟩, rfl⟩ := step
  cases rule with
  | copy copy => exact Or.inr (Or.inr ⟨out, ⟨frames, _, _, input, output, .copyBind copy⟩, rfl⟩)
  | deref => exact Or.inr (Or.inr ⟨out, ⟨frames, _, _, input, output, .derefPS⟩, rfl⟩)
  | write _ write => exact Or.inl ⟨out, ⟨frames, _, _, input, output, write⟩, rfl⟩
  | bind result => exact Or.inl ⟨out, ⟨frames, _, _, input, output, .pure (.letPS result)⟩, rfl⟩

theorem trace_steps {program : Program} {cell : Sparse.Place} {loc : Location}
    {n : Nat} {s s' : Sparse.State} {first last : Thread}
    (run : Concurrent.LocalSteps (TraceStep program cell loc) n first s last s') :
    Concurrent.LocalSteps (Step program) n first s last s' := by
  induction run with
  | refl => exact .refl
  | cons step _ ih => exact .cons (trace_step step) ih

theorem one_offsets (loc : Location) (tag : Sparse.NumericTag) :
    (Sparse.Place.mk loc tag 1).offsets = [loc.2] := by
  simp [Sparse.Place.offsets, List.range_succ]

theorem effective_of_initialized {item : Sparse.Item} {off : Int} {perm : Permission}
    (h : item.effective off = ⟨.initialized, perm⟩) :
    item.entries off = some ⟨.initialized, perm⟩ := by
  cases entry : item.entries off <;> simp_all [Sparse.Item.effective]

private theorem entry_of_active {item : Sparse.Item} (valid : item.Valid) {off : Int}
    (active : (item.effective off).permission = .active) :
    item.entries off = some ⟨.initialized, .active⟩ := by
  cases entry : item.entries off with
  | none => exact (valid.defaultValid (by simpa [Sparse.Item.effective, entry] using active)).elim
  | some perm =>
    have p : perm.permission = .active := by simpa [Sparse.Item.effective, entry] using active
    have i := valid.initialized off perm entry p
    cases perm
    simp_all

theorem init_of_related {calls : List CallId} {old next : Tree} {tag : Tag}
    {prot : Option Protector} {left right : LazyPermission}
    (h : PermEqUpTo calls old next tag prot .forwards left right) : left.init = right.init := by
  cases h <;> first | assumption | rfl

theorem root_entry_of_heap {s : Sparse.State} {b : Block} {item : Sparse.Item} {off : Int}
    (root : Source.rootHeap s b item) (allocated : (s.heap (b, off)).isSome = true) :
    item.entries off = some ⟨.initialized, .active⟩ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp allocated
  have h := root off
  cases entry : item.entries off with
  | none => simp [entry, hv] at h
  | some p =>
    obtain ⟨init, perm⟩ := p
    cases init <;> cases perm <;> simp_all

private theorem singleton_read {s : Sparse.State} {cell : Sparse.Place} {item : Sparse.Item}
    (size : cell.size = 1) (tree : s.blocks cell.location.1 = some [item])
    (tag : item.info.tag = cell.tag) (prot : item.info.protector = none)
    (entry : item.entries cell.location.2 = some ⟨.initialized, .active⟩) :
    s.blocks.read s.calls cell = some s.blocks := by
  have offsets : cell.offsets = [cell.location.2] := by
    cases cell with
    | mk l t n => cases size; exact one_offsets l t
  have access : item.readAt s.calls item.info.path cell.location.2 =
      some ⟨.initialized, .active⟩ := by
    simp [Sparse.Item.readAt, accessRelation, protectorActive, prot, Sparse.Item.effective, entry,
      applyAccessPerm, applyAccessPermInner, Relation.isLocal, afterAccessInit]
  have unchanged : item.read s.calls item.info.path [cell.location.2] = some item := by
    have entries : (fun off => if off ∈ [cell.location.2] then
        item.readAt s.calls item.info.path off else item.entries off) = item.entries := by
      funext off
      by_cases h : off = cell.location.2
      · simp [h, access, entry]
      · simp [h]
    simp only [Sparse.Item.read, List.all_cons, List.all_nil, access, Option.isSome_some,
      Bool.and_true, ↓reduceIte, entries]
  have replace : (fun b => if b = cell.location.1 then some [item] else s.blocks b) =
      s.blocks := by
    funext b
    by_cases h : b = cell.location.1 <;> simp [h, tree]
  simp [Sparse.Blocks.read, tree, Sparse.tagPath, tag, offsets, List.mapM_cons, unchanged, replace]

theorem framed_load_steps {program : Program} {s : Sparse.State} {cell : Sparse.Place}
    {loc : Location} {via : Sparse.NumericTag} {rest : Source.Expr} {v : Int}
    (size : cell.size = 1) (pointer : s.heap cell.location = some (.pointer loc via))
    (read : s.blocks.read s.calls cell = some s.blocks) :
    let afterCopy := seq (.write (.deref (.val [.pointer loc via]) 1) (.val [.integer v])) rest
    let atWrite := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest
    TraceStep program cell loc s (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer v])) rest)
      (.inl afterCopy) s ∧ TraceStep program cell loc s afterCopy (.inl atWrite) s := by
  let value : Source.Result := .val [.integer v]
  have heap : Source.readMem s.heap cell.location.1 cell.location.2 cell.size =
      some [.pointer loc via] := by simp [size, Source.readMem, pointer]
  have copy : TraceHead program cell loc (.copy (.place cell)) s (.val [.pointer loc via]) s [] :=
    .copy (.copyPositive (by simp [size]) heap read)
  exact ⟨⟨_, ⟨[.deref 1, .writeL value, .letRhs none rest], _, _, rfl, rfl, copy⟩, rfl⟩,
    ⟨_, ⟨[.writeL value, .letRhs none rest], _, _, rfl, rfl, .deref⟩, rfl⟩⟩

theorem framed_load {program : Program} {s : Sparse.State} {cell : Sparse.Place}
    {loc : Location} {via : Sparse.NumericTag} {rest : Source.Expr} {v : Int}
    {n : Nat} {next : Thread} {final : Sparse.State}
    (size : cell.size = 1) (pointer : s.heap cell.location = some (.pointer loc via))
    (read : s.blocks.read s.calls cell = some s.blocks)
    (tail : Concurrent.LocalSteps (TraceStep program cell loc) n
      (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest)) s next final) :
    Concurrent.LocalSteps (TraceStep program cell loc) (n + 2)
      (.inl (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer v])) rest)) s next final := by
  obtain ⟨copy, deref⟩ := framed_load_steps (program := program) (rest := rest) (v := v) size pointer read
  exact .cons copy (.cons deref tail)

theorem local_reads {t s : Sparse.State} {cell : Sparse.Place} {loc : Location}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap}
    (related : StateRel scalarRel view owners t s) (wf : Source.StateWF s) (size : cell.size = 1)
    (cleanup : LocalCleanup t s loc cell.location cell.tag) :
    t.blocks.read t.calls cell = some t.blocks ∧ s.blocks.read s.calls cell = some s.blocks := by
  obtain ⟨a, ha, ta, pa, ea⟩ := cleanup.sourceCell.root
  obtain ⟨b, hb, tb, pb, eb⟩ := cleanup.targetCell.root
  have srcEntry := entry_of_active (wf.items _ _ ha a (by simp)) ea
  have block := related.blocks cell.location.1
  rw [ha, hb] at block
  let off := cell.location.2
  have rel : TreeEqual s.calls .forwards [a.project off] [b.project off] := block off
  have path : a.info.path = b.info.path := by
    have h : a.info.path = b.info.path ∧ a.info.protector = b.info.protector := by
      simpa [Sparse.Item.project] using rel.metadata
    exact h.1
  have perms := (rel.permissions (a.project off) (by simp) (b.project off) (by simp) path).2
  have targetInit := (init_of_related perms).symm
  change (b.effective off).init = (a.effective off).init at targetInit
  have targetEntry : b.entries off = some ⟨.initialized, .active⟩ := by
    apply effective_of_initialized
    have hi : (b.effective off).init = .initialized :=
      targetInit.trans (by simp [off, Sparse.Item.effective, srcEntry])
    have hp : (b.effective off).permission = .active := eb
    cases h : b.effective off with
    | mk i p =>
      simp only [h] at hi hp
      cases hi
      cases hp
      rfl
  exact ⟨singleton_read size hb tb pb targetEntry, singleton_read size ha ta pa srcEntry⟩

-- An initialized Reserved source retag is equally activable on the target.

private def rootNode (root : Sparse.NumericTag) : Node :=
  ⟨[root], none, ⟨.initialized, .active⟩⟩

private def retagNode (root via : Sparse.NumericTag) (call : CallId) (p : Permission) : Node :=
  ⟨[root, via], some ⟨call, .strong⟩, ⟨.initialized, p⟩⟩

theorem root_rel (root via : Sparse.NumericTag) :
    accessRelation [root] [root, via] = .descendant true := by
  simp [accessRelation]

private theorem retag_rel (root via : Sparse.NumericTag) :
    accessRelation [root, via] [root] = .ancestor true := by
  simp [accessRelation]

private theorem reserved_permissions {calls : List CallId} {right : Tree}
    {root via : Sparse.NumericTag} {call : CallId} (live : call ∈ calls)
    (related : TreeEqual calls .forwards
      [rootNode root, retagNode root via call (.reserved false)] right)
    {r w : Node} (mr : r ∈ right) (mw : w ∈ right) (rp : r.tag = [root])
    (wp : w.tag = [root, via]) :
    r.perm = ⟨.initialized, .active⟩ ∧ w.perm = ⟨.initialized, .reserved false⟩ := by
  have noDisabled (tag witness : Tag) :
      ¬ DisabledInPractice calls [rootNode root, retagNode root via call (.reserved false)] tag witness := by
    rintro ⟨n, hn, _, _, bad⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> cases bad
  have noFrozen (tag witness : Tag) :
      ¬ FrozenInPractice [rootNode root, retagNode root via call (.reserved false)] tag witness := by
    rintro ⟨n, hn, _, _, bad⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> simp [rootNode, retagNode] at bad
  have notConflicted : ¬ PseudoConflicted calls
      [rootNode root, retagNode root via call (.reserved false)] [root, via] false := by
    intro h
    cases h with
    | cousin n hn rel _ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · simp [rootNode, root_rel] at rel
      · simp [retagNode, accessRelation] at rel
  refine ⟨?_, ?_⟩
  · have eq := (related.permissions (rootNode root) (by simp) r mr rp.symm).2
    change PermEqUpTo _ _ _ _ _ _ ⟨.initialized, .active⟩ r.perm at eq
    generalize r.perm = p at eq ⊢
    cases eq with
    | refl => rfl
    | disabledParent witness h _ _ => exact (noDisabled _ witness h).elim
    | directional _ h => cases h
  · have eq := (related.permissions (retagNode root via call (.reserved false)) (by simp)
      w mw wp.symm).2
    change PermEqUpTo _ _ _ _ (some ⟨call, .strong⟩) _ ⟨.initialized, .reserved false⟩ w.perm at eq
    generalize w.perm = p at eq ⊢
    cases eq with
    | refl => rfl
    | pseudo _ _ h _ => exact (notConflicted h).elim
    | postProtector =>
      rename_i inactive
      exact (Bool.noConfusion ((show protectorActive calls (some ⟨call, .strong⟩) = true by
        simpa [protectorActive] using live).symm.trans inactive))
    | disabledParent witness h _ _ => exact (noDisabled _ witness h).elim
    | frozenParent witness _ _ _ h => exact (noFrozen _ witness h).elim
    | directional _ h => cases h

private theorem reserved_entries {t s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {scalarRel : ScalarRel} {cell : Sparse.Place} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {rS wS rT wT : Sparse.Entries}
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (allocated : (s.heap loc).isSome = true)
    (sTree : s.blocks loc.1 = some [rootItem root rS, retagItem root via call wS])
    (tTree : t.blocks loc.1 = some [rootItem root rT, retagItem root via call wT]) :
    rS loc.2 = some ⟨.initialized, .active⟩ ∧ wS loc.2 = some ⟨.initialized, .reserved false⟩ ∧
    rT loc.2 = some ⟨.initialized, .active⟩ ∧ wT loc.2 = some ⟨.initialized, .reserved false⟩ := by
  have rs : rS loc.2 = some ⟨.initialized, .active⟩ :=
    root_entry_of_heap (framed.wf.roots _ _ sTree (rootItem root rS) (by simp) rfl) allocated
  have ws : wS loc.2 = some ⟨.initialized, .reserved false⟩ := by
    obtain ⟨tree, item, found, mem, path, _, atSite⟩ := framed.frame.protectedEntry
    rw [sTree] at found
    cases found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Sparse.ItemInfo.path, rootInfo] at path
    · exact effective_of_initialized atSite
  have old := framed.related.blocks loc.1
  rw [sTree, tTree] at old
  have one := old loc.2
  have relation : TreeEqual s.calls .forwards
      [rootNode root, retagNode root via call (.reserved false)]
      [(rootItem root rT).project loc.2, (retagItem root via call wT).project loc.2] := by
    simpa [Sparse.Item.project, Sparse.Item.effective, Sparse.ItemInfo.path, rootInfo, retagInfo, rootNode,
      retagNode, rs, ws] using one
  have live : call ∈ s.calls :=
    framed.related.calls ▸ framed.related.live call _ framed.frame.token
  obtain ⟨pr, pw⟩ := reserved_permissions live relation
    (r := (rootItem root rT).project loc.2) (w := (retagItem root via call wT).project loc.2)
    (by simp) (by simp) rfl rfl
  exact ⟨rs, ws, effective_of_initialized pr, effective_of_initialized pw⟩

-- Compute the write using the real sparse borrow access.

theorem write_one {calls : List CallId} {tag : Tag} {item : Sparse.Item}
    {off : Int} {p : LazyPermission} (ok : writeAt calls tag item off = some p) :
    writeItem calls tag [off] item =
      some { item with entries := fun k => if k = off then some p else item.entries k } := by
  simp only [writeItem, List.all_cons, List.all_nil, ok, Option.isSome_some, Bool.and_true, ↓reduceIte]
  congr 2
  funext k
  by_cases h : k = off <;> simp [h, ok]

theorem write_activation {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries}
    (distinct : root ≠ via)
    (rootEntry : re loc.2 = some ⟨.initialized, .active⟩)
    (writerEntry : we loc.2 = some ⟨.initialized, .reserved false⟩) :
    write [rootItem root re, retagItem root via call we] s.calls ⟨loc, via, 1⟩ =
      some ([rootItem root re, retagItem root via call we].map (activateItem via loc.2)) := by
  let r := rootItem root re
  let w := retagItem root via call we
  have ra : writeAt s.calls w.info.path r loc.2 = some ⟨.initialized, .active⟩ := by
    change applyAccessPerm .write (accessRelation [root] [root, via]) false (r.effective loc.2) = _
    simp [root_rel, r, Sparse.Item.effective, rootEntry, applyAccessPerm, applyAccessPermInner,
      Relation.isLocal, afterAccessInit]
  have wa : writeAt s.calls w.info.path w loc.2 = some ⟨.initialized, .active⟩ := by
    simp [writeAt, accessRelation, w, Sparse.Item.effective, writerEntry, applyAccessPerm,
      applyAccessPermInner, Relation.isLocal, afterAccessInit]
  have rStay : writeItem s.calls w.info.path [loc.2] r = some r := by
    rw [write_one ra]
    congr 2
    funext k
    by_cases h : k = loc.2 <;> simp [h, r, rootEntry]
  have wChange : writeItem s.calls w.info.path [loc.2] w = some (activateItem via loc.2 w) := by
    rw [write_one wa]
    simp only [activateItem, w, retagInfo, ↓reduceIte]
  have found : [r, w].find? (fun item => item.info.tag == via) = some w := by
    simp [r, w, rootInfo, retagInfo, distinct]
  have rSame : activateItem via loc.2 r = r := by simp [activateItem, r, rootInfo, distinct]
  change write [r, w] s.calls ⟨loc, via, 1⟩ = some ([r, w].map (activateItem via loc.2))
  simp [write, found, one_offsets, List.mapM_cons, rStay, wChange, rSame]

theorem trace_write_of_access {program : Program} {s : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {items rewritten : Sparse.Tree}
    {v : Int} {rest : Source.Expr} {cell : Sparse.Place}
    (tree : s.blocks loc.1 = some items)
    (access : write items s.calls ⟨loc, via, 1⟩ = some rewritten)
    (allocated : (s.heap loc).isSome = true) :
    TraceStep program cell loc s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest)
      (.inl (seq (.val [.poison]) rest))
      { OpenCall.overwrite s loc (.integer v) with blocks := replaceBlock s.blocks loc.1 rewritten } := by
  obtain ⟨old, heap⟩ := Option.isSome_iff_exists.mp allocated
  have head := OpenCall.Head.write (program := program) (p := ⟨loc, via, 1⟩)
    (value := .integer v) rfl heap tree access
  exact ⟨_, ⟨[.letRhs none rest], _, _, rfl, rfl, .write rfl head⟩, rfl⟩

theorem trace_discard_write {program : Program} {s : Sparse.State} {loc : Location}
    {rest : Source.Expr} {cell : Sparse.Place} :
    TraceStep program cell loc s (seq (.val [.poison]) rest) (asThread rest) s :=
  ⟨rest, ⟨[], _, rest, rfl, rfl, .bind (result := .val [.poison]) rfl⟩, rfl⟩

theorem write_then_let_of_access {program : Program} {s : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {items rewritten : Sparse.Tree}
    {v : Int} {rest : Source.Expr} {cell : Sparse.Place}
    (tree : s.blocks loc.1 = some items)
    (access : write items s.calls ⟨loc, via, 1⟩ = some rewritten)
    (allocated : (s.heap loc).isSome = true) :
    Concurrent.LocalSteps (TraceStep program cell loc) 2
      (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest)) s
      (asThread rest)
      { OpenCall.overwrite s loc (.integer v) with blocks := replaceBlock s.blocks loc.1 rewritten } :=
  .cons (trace_write_of_access tree access allocated) (.cons trace_discard_write .refl)

theorem checked_write_then_let {program : Program} {s : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {items : Sparse.Tree}
    {v : Int} {rest : Source.Expr} {cell : Sparse.Place}
    (tree : s.blocks loc.1 = some items)
    (access : write items s.calls ⟨loc, via, 1⟩ = some (items.map (activateItem via loc.2)))
    (allocated : (s.heap loc).isSome = true) :
    Concurrent.LocalSteps (TraceStep program cell loc) 2
      (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest)) s
      (asThread rest) (activatedState s loc via v) := by
  let next := activatedState s loc via v
  let rewritten := items.map (activateItem via loc.2)
  have eq : replaceBlock s.blocks loc.1 rewritten = next.blocks := by
    funext b
    by_cases h : b = loc.1 <;> simp [next, activatedState, replaceBlock, h, tree, rewritten]
  have run := write_then_let_of_access (program := program) (rest := rest) (cell := cell)
    (v := v) tree access allocated
  rw [eq] at run
  exact run

private theorem write_then_let {program : Program} {s : Sparse.State} {loc : Location}
    {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {v : Int} {rest : Source.Expr} {cell : Sparse.Place}
    (distinct : root ≠ via) (tree : s.blocks loc.1 = some [rootItem root re, retagItem root via call we])
    (rootEntry : re loc.2 = some ⟨.initialized, .active⟩)
    (writerEntry : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (allocated : (s.heap loc).isSome = true) :
    Concurrent.LocalSteps (TraceStep program cell loc) 2
      (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest)) s
      (asThread rest) (activatedState s loc via v) :=
  checked_write_then_let tree (write_activation distinct rootEntry writerEntry) allocated

-- Transport over the one-entry update.

theorem activate_info (via : Sparse.NumericTag) (off : Int) (item : Sparse.Item) :
    (activateItem via off item).info = item.info := by
  unfold activateItem
  split <;> rfl

theorem activate_at_other (via : Sparse.NumericTag) (item : Sparse.Item) {off k : Int}
    (hne : k ≠ off) : (activateItem via off item).effective k = item.effective k := by
  by_cases h : item.info.tag = via <;> simp [activateItem, Sparse.Item.effective, h, hne]

theorem root_stays {root via : Sparse.NumericTag} (ne : root ≠ via)
    (entries : Sparse.Entries) (off : Int) :
    activateItem via off (rootItem root entries) = rootItem root entries := by
  simp [activateItem, rootInfo, ne]

theorem writer_active (root via : Sparse.NumericTag) (call : CallId)
    (entries : Sparse.Entries) (off : Int) :
    (activateItem via off (retagItem root via call entries)).effective off =
      ⟨.initialized, .active⟩ := by
  simp [activateItem, retagInfo, Sparse.Item.effective]

theorem changed_block {s : Sparse.State} {b : Block} {tree : Sparse.Tree}
    {loc : Location} {via : Sparse.NumericTag} {v : Int}
    (same : b = loc.1) (old : s.blocks b = some tree) :
    (activatedState s loc via v).blocks b = some (tree.map (activateItem via loc.2)) := by
  subst b
  simp [activatedState, old]

theorem other_block (s : Sparse.State) (loc : Location) (via : Sparse.NumericTag) (v : Int)
    {b : Block} (different : b ≠ loc.1) :
    (activatedState s loc via v).blocks b = s.blocks b := by
  simp [activatedState, different]

theorem overwrite_domain (s : Sparse.State) (loc : Location) (v : Int)
    (allocated : (s.heap loc).isSome = true) (l : Location) :
    ((OpenCall.overwrite s loc (.integer v)).heap l).isSome = (s.heap l).isSome := by
  by_cases h : l = loc <;> simp [OpenCall.overwrite, h, allocated]

theorem domain (s : Sparse.State) (loc : Location) (via : Sparse.NumericTag) (v : Int)
    (allocated : (s.heap loc).isSome = true) (l : Location) :
    ((activatedState s loc via v).heap l).isSome = (s.heap l).isSome :=
  overwrite_domain s loc v allocated l

theorem activate_layout (s : Sparse.State) (loc : Location) (via : Sparse.NumericTag) (v : Int) :
    (activatedState s loc via v).blocks.layout = s.blocks.layout := by
  funext b
  by_cases h : b = loc.1
  · subst b
    simp [Sparse.Blocks.layout, activatedState, List.map_map, Function.comp_def, activate_info]
  · simp [Sparse.Blocks.layout, other_block s loc via v h]

theorem other_tree {s : Sparse.State} {loc : Location} {via : Sparse.NumericTag}
    {v : Int} {b : Block} {old : Sparse.Tree}
    (tree : s.blocks loc.1 = some old) {out : Sparse.Tree}
    (found : (activatedState s loc via v).blocks b = some out) :
    (b = loc.1 ∧ out = old.map (activateItem via loc.2)) ∨
      (b ≠ loc.1 ∧ s.blocks b = some out) := by
  by_cases h : b = loc.1
  · subst b
    exact Or.inl ⟨rfl, Option.some.inj (found.symm.trans (changed_block rfl tree))⟩
  · exact Or.inr ⟨h, (other_block s loc via v h).symm.trans found⟩

theorem pair_paths {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {a b : Sparse.Item}
    (ma : a ∈ [rootItem root re, retagItem root via call we])
    (mb : b ∈ [rootItem root re, retagItem root via call we]) :
    accessRelation a.info.path b.info.path ≠ .cousin := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
  rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;>
    simp [rootInfo, retagInfo, Sparse.ItemInfo.path, accessRelation]

theorem after_entry {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {off : Int} (distinct : root ≠ via) (r : re off = some ⟨.initialized, .active⟩)
    {item : Sparse.Item} (mem : item ∈ [rootItem root re, retagItem root via call we]) :
    (activateItem via off item).effective off = ⟨.initialized, .active⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · rw [root_stays distinct]
    simp [Sparse.Item.effective, r]
  · exact writer_active _ _ _ _ _

theorem keeps_init {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {off : Int} (distinct : root ≠ via) (w : we off = some ⟨.initialized, .reserved false⟩)
    {item : Sparse.Item} (mem : item ∈ [rootItem root re, retagItem root via call we]) (k : Int) :
    ((activateItem via off item).effective k).init = (item.effective k).init := by
  by_cases h : k = off
  · subst k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · rw [root_stays distinct]
    · rw [writer_active]
      simp [Sparse.Item.effective, w]
  · rw [activate_at_other via item h]

theorem updated_valid {root via : Sparse.NumericTag} {call : CallId} {we : Sparse.Entries}
    {off : Int} (valid : (retagItem root via call we).Valid) :
    (activateItem via off (retagItem root via call we)).Valid := by
  obtain ⟨support, covers⟩ := valid.finite
  refine ⟨⟨off :: support, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k h
    by_cases hk : k = off
    · simp [hk]
    · exact List.mem_cons_of_mem _ (covers k (by simpa [activateItem, retagInfo, hk] using h))
  · rw [activate_info]
    exact valid.defaultValid
  · intro k h
    rw [activate_info] at h
    by_cases hk : k = off
    · subst k
      rw [writer_active]
      simp
    · rw [activate_at_other via _ hk]
      exact valid.reservedIM k h
  · intro k perm h
    by_cases hk : k = off
    · subst k
      have eq : (⟨.initialized, .active⟩ : LazyPermission) = perm := by
        simpa [activateItem, retagInfo] using h
      subst perm
      exact fun _ => rfl
    · exact valid.initialized k perm (by simpa [activateItem, retagInfo, hk] using h)
  · intro k perm h notDisabled
    rw [activate_info] at notDisabled ⊢
    by_cases hk : k = off
    · subst k
      have eq : (⟨.initialized, .active⟩ : LazyPermission) = perm := by
        simpa [activateItem, retagInfo] using h
      subst perm
      trivial
    · exact valid.reachable k perm (by simpa [activateItem, retagInfo, hk] using h)
        notDisabled

private theorem mapped_parent {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {a b : Sparse.Item} (off : Int)
    (ma : a ∈ [rootItem root re, retagItem root via call we])
    (mb : b ∈ [rootItem root re, retagItem root via call we])
    (parent : Source.childOrSelf (activateItem via off a) (activateItem via off b)) :
    Source.childOrSelf a b := by
  rcases parent with eq | ancestor
  · have info := congrArg Sparse.Item.info eq
    rw [activate_info, activate_info] at info
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
    · exact Or.inl rfl
    · simp [rootInfo, retagInfo] at info
    · simp [rootInfo, retagInfo] at info
    · exact Or.inl rfl
  · exact Or.inr (by simpa only [activate_info] using ancestor)

private theorem activation_wf {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {v : Int}
    (wf : Source.StateWF s) (allocated : (s.heap loc).isSome = true) (distinct : root ≠ via)
    (tree : s.blocks loc.1 = some [rootItem root re, retagItem root via call we])
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩) :
    Source.StateWF (activatedState s loc via v) := by
  let next := activatedState s loc via v
  have absent (l : Location) : next.heap l = none ↔ s.heap l = none := by
    have h := domain s loc via v allocated l
    change (next.heap l).isSome = (s.heap l).isSome at h
    simp only [← Option.not_isSome_iff_eq_none, h]
  have rootHeap (b : Block) (item : Sparse.Item) (old : Source.rootHeap s b item) :
      Source.rootHeap next b item := by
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
      sameBlocks := fun b => (wf.metadata.sameBlocks b).trans
        (exists_congr fun off => not_congr (absent (b, off)).symm) }
  · intro b out h item mem
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨old, mo, rfl⟩ := List.mem_map.mp mem
      have good := wf.items _ _ tree old mo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mo
      rcases mo with rfl | rfl
      · rwa [root_stays distinct]
      · exact updated_valid good
    · exact wf.items _ _ hb item mem
  · intro b out h item mem root
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨old, mo, rfl⟩ := List.mem_map.mp mem
      rw [activate_info] at root
      have good := wf.roots _ _ tree old mo root
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mo
      rcases mo with rfl | rfl
      · rw [root_stays distinct]
        exact rootHeap _ _ good
      · simp [retagInfo] at root
    · exact rootHeap _ _ (wf.roots _ _ hb item mem root)
  · intro b out h a ma c mc parent off init
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [keeps_init distinct w hc off] at init
      rw [keeps_init distinct w ha off]
      exact wf.moreInit _ _ tree a ha c hc (mapped_parent loc.2 ha hc parent) off init
    · exact wf.moreInit _ _ hb a ma c mc parent off init
  · intro b out h a ma c mc parent off active
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      by_cases he : off = loc.2
      · subst off
        rw [after_entry distinct r ha]
      · rw [activate_at_other via c he] at active
        rw [activate_at_other via a he]
        exact wf.moreActive _ _ tree a ha c hc (mapped_parent loc.2 ha hc parent) off active
    · exact wf.moreActive _ _ hb a ma c mc parent off active
  · intro b out h a ma c mc parent off initialized live
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      by_cases he : off = loc.2
      · subst off
        rw [after_entry distinct r ha]
        simp
      · rw [activate_at_other via c he] at initialized
        rw [activate_at_other via a he]
        rw [activate_info] at live
        exact wf.protectedParents _ _ tree a ha c hc (mapped_parent loc.2 ha hc parent) off initialized live
    · exact wf.protectedParents _ _ hb a ma c mc parent off initialized live
  · intro b out h a ma c mc cousin off init active
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [activate_info, activate_info] at cousin
      exact (pair_paths ha hc cousin).elim
    · exact wf.noActiveCousins _ _ hb a ma c mc cousin off init active

private theorem active_pair_eq {calls : List CallId} (root via : Sparse.NumericTag) (call : CallId) :
    TreeEqual calls .forwards [rootNode root, retagNode root via call .active]
      [rootNode root, retagNode root via call .active] := by
  refine ⟨rfl, ?_⟩
  intro a ma b mb he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
  rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
  · exact ⟨rfl, .refl _⟩
  · simp [rootNode, retagNode] at he
  · simp [rootNode, retagNode] at he
  · exact ⟨rfl, .refl _⟩

private theorem active_blocks {t s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {reS weS reT weT : Sparse.Entries}
    (old : BlocksEqual s.calls s.blocks t.blocks) (distinct : root ≠ via)
    (st : s.blocks loc.1 = some [rootItem root reS, retagItem root via call weS])
    (tt : t.blocks loc.1 = some [rootItem root reT, retagItem root via call weT])
    (rS : reS loc.2 = some ⟨.initialized, .active⟩) (rT : reT loc.2 = some ⟨.initialized, .active⟩) :
    BlocksEqual s.calls (activatedState s loc via 10).blocks (activatedState t loc via 0).blocks := by
  intro b
  by_cases he : b = loc.1
  · subst b
    rw [changed_block rfl st, changed_block rfl tt]
    intro off
    by_cases here : off = loc.2
    · subst off
      have projected (re we : Sparse.Entries) (h : re loc.2 = some ⟨.initialized, .active⟩) :
          ([rootItem root re, retagItem root via call we].map (activateItem via loc.2)).map
              (Sparse.Item.project loc.2) = [rootNode root, retagNode root via call .active] := by
        simp [distinct, Sparse.Item.project, rootNode, retagNode,
          rootInfo, retagInfo, Sparse.Item.effective, Sparse.ItemInfo.path, h, activateItem]
      rw [projected _ _ rS, projected _ _ rT]
      exact active_pair_eq root via call
    · have project (re we : Sparse.Entries) :
          ([rootItem root re, retagItem root via call we].map (activateItem via loc.2)).map
            (Sparse.Item.project off) = [rootItem root re, retagItem root via call we].map
              (Sparse.Item.project off) := by
        simp only [List.map_map, Function.comp_def, Sparse.Item.project, activate_info,
          activate_at_other via _ here]
        rfl
      rw [project _ _, project _ _]
      have h := old loc.1
      rw [st, tt] at h
      exact h off
  · rw [other_block s loc via 10 he, other_block t loc via 0 he]
    exact old b

private theorem active_private {view : HeapletView} {owners : CallMap} {tag : Tag} {loc l : Location} :
    view.privateAt owners l → (activeView view tag loc).privateAt owners l := by
  rintro (localAt | ⟨c, t, payload, unique, lookup, member⟩)
  · exact Or.inl localAt
  · exact Or.inr ⟨c, t, payload, Or.inr unique, lookup, member⟩

theorem activation_related_with_blocks {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {bs bt : Sparse.Blocks} {tag : Tag} {call : CallId}
    (related : StateRel scalarRel view owners t s)
    (allocated : (s.heap loc).isSome = true)
    (token : owners call = some [(tag, loc)])
    (blocks : BlocksEqual s.calls bs bt) :
    StateRel scalarRel (activeView view tag loc) owners { OpenCall.overwrite t loc (.integer 0) with blocks := bt }
      { OpenCall.overwrite s loc (.integer 10) with blocks := bs } := by
  have targetAllocated : (t.heap loc).isSome = true := (related.heapDomain loc).symm.trans allocated
  refine ⟨?_, blocks, related.nextTag, related.nextCall, related.calls, ?_, related.live, related.uniqueOwner⟩
  · intro l
    exact (overwrite_domain s loc 10 allocated l).trans
      ((related.heapDomain l).trans (overwrite_domain t loc 0 targetAllocated l).symm)
  · intro l hit
    by_cases atSite : l = loc
    · subst l
      exact Or.inr (Or.inr ⟨call, tag, [(tag, loc)], Or.inl ⟨rfl, rfl⟩, token, by simp⟩)
    · have present := (overwrite_domain t loc 0 targetAllocated l).symm.trans hit
      rcases related.heap l present with publicByte | privateByte
      · exact Or.inl (by simpa [PublicAt, OpenCall.overwrite, atSite] using publicByte)
      · exact Or.inr (active_private privateByte)

theorem activation_related {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {via : Sparse.NumericTag} {tag : Tag} {call : CallId}
    (related : StateRel scalarRel view owners t s)
    (allocated : (s.heap loc).isSome = true)
    (token : owners call = some [(tag, loc)])
    (blocks : BlocksEqual s.calls (activatedState s loc via 10).blocks (activatedState t loc via 0).blocks) :
    StateRel scalarRel (activeView view tag loc) owners (activatedState t loc via 0) (activatedState s loc via 10) :=
  activation_related_with_blocks related allocated token blocks

theorem cleanup_transport {t s t' s' : Sparse.State} {loc localLoc : Location}
    {localTag : Sparse.NumericTag} (cleanup : LocalCleanup t s loc localLoc localTag)
    (td : ∀ l, (t'.heap l).isSome = (t.heap l).isSome)
    (sd : ∀ l, (s'.heap l).isSome = (s.heap l).isSome)
    (tb : t'.blocks localLoc.1 = t.blocks localLoc.1)
    (sb : s'.blocks localLoc.1 = s.blocks localLoc.1) :
    LocalCleanup t' s' loc localLoc localTag := by
  have carry {a b : Sparse.State} (dom : ∀ l, (b.heap l).isSome = (a.heap l).isSome)
      (block : b.blocks localLoc.1 = a.blocks localLoc.1) (h : LocalCell a localLoc localTag) :
      LocalCell b localLoc localTag :=
    ⟨fun off => (congrArg (· = true) (dom (localLoc.1, off))).to_iff.trans (h.cell off),
      by rw [block]; exact h.root⟩
  exact ⟨cleanup.separate, carry td tb cleanup.targetCell, carry sd sb cleanup.sourceCell⟩

private theorem preserved_site {view : HeapletView} {owners : CallMap} {loc : Location}
    {t s t' s' : Sparse.State} {cell : Sparse.Place} {root via : Sparse.NumericTag} {call : CallId}
    (site : Site cell loc root via call t s) (kept : PreservesCaller view owners loc t s t' s') :
    Site cell loc root via call t' s' :=
  ⟨site.size, cleanup_transport site.cleanup kept.targetDomain kept.sourceDomain
      (congrFun kept.targetBlocks _) (congrFun kept.sourceBlocks _),
    (kept.sourceDomain loc).trans site.allocated,
    by simpa only [RetagAllocation, kept.targetBlocks] using site.targetTree,
    by simpa only [RetagAllocation, kept.sourceBlocks] using site.sourceTree⟩

private theorem derived_frame {view : HeapletView} {owners : CallMap} {loc : Location}
    {t s : Sparse.State} {cell : Sparse.Place} {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries}
    (old : OpenCall.Frame view owners call [root, via] cell.location loc (.reserved false) t s)
    (tree : s.blocks loc.1 = some [rootItem root re, retagItem root via call we])
    (distinct : root ≠ via) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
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
  · intro b out h item mem off protects initialized
    rcases other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨origin, pm, rfl⟩ := List.mem_map.mp mem
      rw [activate_info] at protects ⊢
      rw [keeps_init distinct w pm off] at initialized
      exact old.footprint _ _ tree origin pm off protects initialized
    · exact old.footprint b out hb item mem off protects initialized

private theorem derived_owned {view : HeapletView} {owners : CallMap} {loc : Location}
    {s : Sparse.State} {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    (tree : s.blocks loc.1 = some [rootItem root re, retagItem root via call we])
    (token : owners call = some [([root, via], loc)]) :
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc := by
  refine ⟨by simp [activatedState, OpenCall.overwrite], Or.inl ⟨rfl, rfl⟩, token, ?_, ?_⟩
  · intro out look item mem child
    have outEq := Option.some.inj (look.symm.trans (changed_block rfl tree))
    subst out
    obtain ⟨origin, hm, rfl⟩ := List.mem_map.mp mem
    rw [activate_info] at child
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [rootInfo, retagInfo, Sparse.ItemInfo.path, accessRelation] at child
  · intro out look item mem cousin
    have outEq := Option.some.inj (look.symm.trans (changed_block rfl tree))
    subst out
    obtain ⟨origin, hm, rfl⟩ := List.mem_map.mp mem
    rw [activate_info] at cousin
    exact (pair_paths hm (List.mem_cons_of_mem _ (List.mem_singleton_self _)) cousin).elim

-- Compose the concrete steps and pass their evidence across the calls.

theorem activate_after_f_trace {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Site cell loc root via call t s) :
    Concurrent.LocalSteps (TraceStep programT cell loc) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (TraceStep programS cell loc) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) := by
  obtain ⟨reS, weS, st⟩ := site.sourceTree
  obtain ⟨reT, weT, tt⟩ := site.targetTree
  have layout : s.blocks.layout loc.1 = some [rootInfo root, retagInfo root via call] := by
    simp [Sparse.Blocks.layout, st]
  have distinct : root ≠ via := by
    simpa [rootInfo, retagInfo] using (framed.wf.metadata.treeValid _ _ layout).2.1
  obtain ⟨rS, wS, rT, wT⟩ := reserved_entries framed site.allocated st tt
  have tAllocated := (framed.related.heapDomain loc).symm.trans site.allocated
  obtain ⟨readT, readS⟩ := local_reads framed.related framed.wf site.size site.cleanup
  have loadT := framed_load (program := programT) site.size framed.frame.targetPointer readT
    (write_then_let distinct tt rT wT tAllocated (v := 0)
      (rest := seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true)))
  have loadS := framed_load (program := programS) site.size framed.frame.sourcePointer readS
    (write_then_let distinct st rS wS site.allocated (v := 10)
      (rest := seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false)))
  have rel := activation_related framed.related site.allocated framed.frame.token
    (active_blocks framed.related.blocks distinct st tt rS rT)
  have wf := activation_wf (v := 10) framed.wf site.allocated distinct st rS wS
  have frame := derived_frame framed.frame st distinct wS site.cleanup.separate
  have owned := derived_owned (view := view) st framed.frame.token
  have cleanup := cleanup_transport site.cleanup (domain t loc via 0 tAllocated)
    (domain s loc via 10 site.allocated) (other_block t loc via 0 site.cleanup.separate)
    (other_block s loc via 10 site.cleanup.separate)
  exact ⟨loadT, loadS, ⟨rel, wf, frame⟩, owned, cleanup, by simp [activatedState, OpenCall.overwrite]⟩

theorem activate_after_f {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Site cell loc root via call t s) :
    Concurrent.LocalSteps (Step programT) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (Step programS) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) := by
  obtain ⟨target, source, rest⟩ := activate_after_f_trace (programT := programT)
    (programS := programS) argGT argGS framed site
  exact ⟨trace_steps target, trace_steps source, rest⟩

theorem resume_f_then_g {programT programS : Program} {scalarRel : ScalarRel}
    {resultRel : OpenCall.ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {root via : Sparse.NumericTag} {cell : Sparse.Place} {loc : Location}
    {t s fT fS finalT finalS : Sparse.State}
    {argFT argFS argGT argGS retFT retFS retGT retGS : Source.Result}
    {fnFT fnFS fnGT fnGS : OpenCall.Function}
    (lookupFT : programT "f" = some fnFT) (lookupFS : programS "f" = some fnFS)
    (lookupGT : programT "g" = some fnGT) (lookupGS : programS "g" = some fnGS)
    (fBody : OpenCall.PublicRun programT programS scalarRel resultRel view owners loc
      (fnFT.apply argFT) t (fnFS.apply argFS) s retFT fT retFS fS)
    (gBody : OpenCall.PublicRun programT programS scalarRel resultRel (activeView view [root, via] loc) owners loc
      (fnGT.apply argGT) (activatedState fT loc via 0) (fnGS.apply argGS) (activatedState fS loc via 10)
      retGT finalT retGS finalS)
    (initial : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Site cell loc root via call t s) :
    ContinuationRun (Step programT) (Step programS)
      (.inl (seq (OpenCall.callExpr "f" argFT) (OpenCall.afterF cell call argGT true)))
      (.inl (seq (OpenCall.callExpr "f" argFS) (OpenCall.afterF cell call argGS false)))
      (asThread (OpenCall.afterG cell call true)) (asThread (OpenCall.afterG cell call false)) t s finalT finalS ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      finalT finalS ∧
    ActivatedRetag finalS call [root, via] loc ∧
    ProtectedScalar (activeView view [root, via] loc) owners finalS call [root, via] loc ∧
    LocalCleanup finalT finalS loc cell.location cell.tag ∧ finalT.heap loc = some (.integer 0) := by
  obtain ⟨_, _, afterF, keptF⟩ := OpenCall.resume_call
    (restT := OpenCall.afterF cell call argGT true) (restS := OpenCall.afterF cell call argGS false)
    lookupFT lookupFS fBody initial
  obtain ⟨runT, runS, activated, owned, cleanup, zero⟩ :=
    activate_after_f (programT := programT) (programS := programS) argGT argGS afterF
      (preserved_site site keptF)
  have bridge : ContinuationRun (Step programT) (Step programS)
      (asThread (OpenCall.afterF cell call argGT true)) (asThread (OpenCall.afterF cell call argGS false))
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true)))
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) fT fS
      (activatedState fT loc via 0) (activatedState fS loc via 10) :=
    ⟨⟨4, by decide, runT⟩, ⟨4, by decide, runS⟩⟩
  obtain ⟨runs, framed, retag, keptG⟩ := OpenCall.resume_f_then_g (includes_call programT)
    (includes_call programS) lookupFT lookupFS lookupGT lookupGS fBody
    (fun _ => ⟨bridge, activated⟩) gBody initial
  exact ⟨runs, framed, retag, OpenCall.preserve_store_premises keptG owned cleanup zero⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
