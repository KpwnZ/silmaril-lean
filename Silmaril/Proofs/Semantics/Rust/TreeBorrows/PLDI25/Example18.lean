module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open ProtectorEnd

private theorem unique_at {s : Sparse.State} (wf : Source.StateWF s)
    {b : Block} {tree : Sparse.Tree} (hb : s.blocks b = some tree) :
    (tree.map (fun item => item.info.tag)).Nodup := by
  have layout : s.blocks.layout b = some (tree.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, hb]
  simpa [List.map_map, Function.comp_def] using (wf.metadata.treeValid _ _ layout).2.1

private theorem eq_of_tag {tree : Sparse.Tree}
    (unique : (tree.map (fun item => item.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ tree) (hb : b ∈ tree) (same : a.info.tag = b.info.tag) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have equal : (tree.map (fun item => item.info.tag))[i]'(by simpa using hi) =
      (tree.map (fun item => item.info.tag))[j]'(by simpa using hj) := by simpa using same
  have indices := unique.getElem_inj.mp equal
  subst j
  rfl

private theorem eq_of_path {tree : Sparse.Tree}
    (unique : (tree.map (fun item => item.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ tree) (hb : b ∈ tree) (same : a.info.path = b.info.path) :
    a = b :=
  eq_of_tag unique ha hb (by simpa [Sparse.ItemInfo.path] using congrArg List.getLast? same)

private theorem child_or_self {tree : Sparse.Tree}
    (unique : (tree.map (fun item => item.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ tree) (hb : b ∈ tree) (pref : a.info.path <+: b.info.path) :
    Source.childOrSelf a b := by
  have mem : a.info.tag ∈ b.info.path := pref.mem (by simp [Sparse.ItemInfo.path])
  rcases List.mem_append.mp mem with parent | self
  · exact Or.inr parent
  · exact Or.inl (eq_of_tag unique ha hb (List.mem_singleton.mp self))

private theorem filter_single {tree : Sparse.Tree} {f : Sparse.Item → Option (Tag × Access)}
    {writer : Sparse.Item} {event : Tag × Access}
    (nd : (tree.map (fun item => item.info.tag)).Nodup) (mem : writer ∈ tree)
    (entry : f writer = some event) (only : ∀ item ∈ tree, f item ≠ none → item = writer) :
    tree.filterMap f = [event] := by
  induction tree with
  | nil => simp at mem
  | cons item rest ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [List.filterMap_cons_some entry]
      congr 1
      apply List.filterMap_eq_nil_iff.mpr
      intro a ha
      apply Classical.byContradiction
      intro h
      have same := only a (List.mem_cons_of_mem _ ha) h
      subst a
      exact nd.1 (List.mem_map_of_mem ha)
    · have empty : f item = none := by
        apply Classical.byContradiction
        intro h
        have same := only item (by simp) h
        subst item
        exact nd.1 (List.mem_map_of_mem tail)
      rw [List.filterMap_cons_none empty]
      exact ih nd.2 tail (fun a ha => only a (List.mem_cons_of_mem _ ha))

private def writerAt (tag : Tag) (loc : Location) (b : Block) (off : Int) : Option Tag :=
  if (b, off) = loc then some tag else none

private def exitPlan (loc : Location) : EndPlan := ⟨[loc.1], fun _ => [loc.2]⟩

private theorem activated_shape {s : Sparse.State} {call : CallId} {tag : Tag} {loc : Location}
    (wf : Source.StateWF s) (retag : ActivatedRetag s call tag loc) :
    ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls call (writerAt tag loc b off) := by
  obtain ⟨writerTree, writer, hw, mw, tagEq, prot, writerActive⟩ := retag.active
  intro b tree hb off
  let event : Sparse.Item → Option (Tag × Access) := fun item =>
    if item.info.protector.map Protector.call == some call &&
        (item.effective off).init == .initialized then
      some (item.info.path, if (item.effective off).permission == .active then .write else .read)
    else none
  have snapshot : Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call =
      tree.filterMap event := by simp only [Tree.protectorEndAccesses, List.filterMap_map]; rfl
  have scheduled : ∀ item ∈ tree, event item ≠ none →
      (b, off) = loc ∧ item.info.path = tag := by
    intro item mem hasEvent
    by_cases p : item.info.protector.map Protector.call = some call
    · by_cases i : (item.effective off).init = .initialized
      · obtain ⟨bl, ofl, path⟩ := retag.footprint b tree hb item mem off p i
        exact ⟨Prod.ext bl ofl, path⟩
      · exact (hasEvent (by simp [event, i])).elim
    · have h : (item.info.protector.map Protector.call == some call) = false :=
        beq_eq_false_iff_ne.mpr p
      exact (hasEvent (by simp only [event, h, Bool.false_and, Bool.false_eq_true, ↓reduceIte])).elim
  by_cases atLoc : (b, off) = loc
  · have beq := congrArg Prod.fst atLoc
    have oeq := congrArg Prod.snd atLoc
    change b = loc.1 at beq
    change off = loc.2 at oeq
    subst b off
    have sameTree := Option.some.inj (hb.symm.trans hw)
    subst tree
    have nd := unique_at wf hw
    have writerInit : (writer.effective loc.2).init = .initialized := by
      have valid := wf.items _ _ hw writer mw
      cases entry : writer.entries loc.2 with
      | none =>
        have defaultActive : writer.info.defaultPerm = .active := by
          simpa [Sparse.Item.effective, entry] using writerActive
        exact (valid.defaultValid defaultActive).elim
      | some perm =>
        have active : perm.permission = .active := by
          simpa [Sparse.Item.effective, entry] using writerActive
        simpa [Sparse.Item.effective, entry] using valid.initialized loc.2 perm entry active
    have one : writerAt tag loc loc.1 loc.2 = some tag := by simp [writerAt]
    rw [one]
    refine ⟨?_, ?_, ?_⟩
    · rw [snapshot]
      change writerTree.filterMap event = [(tag, .write)]
      apply filter_single nd mw
      · simp [event, prot, writerInit, writerActive, tagEq]
      · intro item mem hit
        exact eq_of_path nd mem mw ((scheduled item mem hit).2.trans tagEq.symm)
    · intro via hVia node hNode pref
      have viaEq : writer.info.path = via := by simpa [tagEq] using hVia
      obtain ⟨item, mem, rfl⟩ := List.mem_map.mp hNode
      have parent := child_or_self nd mem mw (by simpa [Sparse.Item.project, ← viaEq] using pref)
      have i := wf.moreInit _ _ hw item mem writer mw parent loc.2 writerInit
      have p := wf.moreActive _ _ hw item mem writer mw parent loc.2 writerActive
      rcases h : item.effective loc.2 with ⟨init, permission⟩
      simp_all only [Sparse.Item.project]
    · intro via hVia node hNode cousin initialized
      have viaEq : writer.info.path = via := by simpa [tagEq] using hVia
      obtain ⟨item, mem, rfl⟩ := List.mem_map.mp hNode
      by_cases live : protectorActive s.calls item.info.protector = true
      · have initialized' : (item.effective loc.2).init = .initialized := initialized
        have protectedInit : Source.activeOrProtectedInit s.calls item loc.2 :=
          Or.inr ⟨Or.inl live, initialized'⟩
        have different : accessRelation item.info.path writer.info.path = .cousin := by
          simpa [Sparse.Item.project, ← viaEq] using cousin
        exact (wf.noActiveCousins _ _ hw item mem writer mw different _ protectedInit writerActive).elim
      · simpa [Sparse.Item.project] using live
  · refine ⟨?_, ?_, ?_⟩
    · rw [snapshot]
      have zero : writerAt tag loc b off = none := by simp [writerAt, atLoc]
      rw [zero]
      apply List.filterMap_eq_nil_iff.mpr
      intro item mem
      apply Classical.byContradiction
      intro h
      exact atLoc (scheduled item mem h).1
    · simp [writerAt, atLoc]
    · simp [writerAt, atLoc]

private theorem activated_cover {s : Sparse.State} {call : CallId} {tag : Tag} {loc : Location}
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls call (writerAt tag loc b off)) :
    (exitPlan loc).Covers s.blocks call := by
  intro b tree hb off scheduled
  rw [(shape b tree hb off).snapshot] at scheduled
  by_cases h : (b, off) = loc
  · exact ⟨List.mem_singleton.mpr (congrArg Prod.fst h),
      List.mem_singleton.mpr (congrArg Prod.snd h)⟩
  · simp [writerAt, h] at scheduled

private theorem filled_head_stuck {s s' : Sparse.State} {redex reduct : Source.Expr}
    {spawned : List Source.Expr} (base : BaseStep redex s reduct s' spawned) (frames : List Source.Frame) :
    (Source.fill frames redex).toResult = none := by
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
  · cases base with
    | headImpure expr _ => cases expr; rfl
    | letPS _ => rfl
  · rw [List.concat_eq_append, show Source.fill (inner ++ [frame]) redex =
        frame.fill (Source.fill inner redex) from List.foldl_append]
    cases frame <;> rfl

private theorem exit_head_inv {call : CallId} {s s' : Sparse.State} {e' : Source.Expr}
    (head : BaseStep (.endCall (.val [.callId call])) s e' s' []) :
    e' = .val [.poison] ∧ ∃ plan blocks, call ∈ s.calls ∧ plan.Covers s.blocks call ∧
      accessAll s.blocks s.calls call plan = some blocks ∧
      s' = { s with blocks, calls := s.calls.filter (· != call) } := by
  cases head with
  | headImpure expr bor =>
    cases expr
    cases bor with
    | endCallIS live cover run => exact ⟨rfl, _, _, live, cover, run, rfl⟩

theorem step_exit_iff {call : CallId} {s s' : Sparse.State} {next : Thread} :
    Step s (exit call) next s' ↔
      next = .inl afterExit ∧ ∃ plan blocks, call ∈ s.calls ∧ plan.Covers s.blocks call ∧
        accessAll s.blocks s.calls call plan = some blocks ∧
        s' = { s with blocks, calls := s.calls.filter (· != call) } := by
  constructor
  · rintro ⟨e', prim, rfl⟩
    obtain ⟨frames, redex, reduct, input, rfl, head⟩ := prim
    rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
    · change exit call = redex at input
      subst redex
      cases head with
      | headImpure expr _ => cases expr
      | letPS res => cases res
    · rw [List.concat_eq_append, show Source.fill (inner ++ [frame]) redex =
          frame.fill (Source.fill inner redex) from List.foldl_append] at input
      cases frame <;> simp only [exit, Source.Frame.fill, reduceCtorEq, Expr.letE.injEq] at input
      obtain ⟨rfl, hre, rfl⟩ := input
      rcases List.eq_nil_or_concat inner with rfl | ⟨inner, frame, rfl⟩
      · change .endCall (.val [.callId call]) = redex at hre
        subst redex
        obtain ⟨rfl, details⟩ := exit_head_inv head
        exact ⟨rfl, details⟩
      · rw [List.concat_eq_append, show Source.fill (inner ++ [frame]) redex =
            frame.fill (Source.fill inner redex) from List.foldl_append] at hre
        cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.endCall.injEq] at hre
        have h := filled_head_stuck head inner
        rw [← hre] at h
        cases h
  · rintro ⟨rfl, plan, blocks, live, cover, run, rfl⟩
    exact ⟨afterExit, ⟨[.letRhs none (.val [])], _, _, rfl, rfl,
      .headImpure (.endCallBS call) (.endCallIS live cover run)⟩, rfl⟩

theorem after_exit_step (s : Sparse.State) : Step s afterExit (.inr (.val [])) s :=
  ⟨.val [], ⟨[], _, _, rfl, rfl, .letPS rfl⟩, rfl⟩

private theorem successful_access {s : Sparse.State} {call : CallId} {plan : EndPlan}
    {blocks : Sparse.Blocks} (live : call ∈ s.calls)
    (run : endCall s call plan = some { s with blocks, calls := s.calls.filter (· != call) }) :
    accessAll s.blocks s.calls call plan = some blocks := by
  cases access : accessAll s.blocks s.calls call plan with
  | none => simp [endCall, live, access] at run
  | some out =>
    simp [endCall, live, access] at run
    cases run
    rfl

theorem publish_singleton {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc : Location}
    (related : StateRel scalarRel view owners target source)
    (singleton : owners call = some [(tag, loc)])
    (publicByte : PublicAt scalarRel target.heap source.heap loc) :
    StateRel scalarRel (view.publish tag) (owners.emptyPayload call) target source ∧
      Published scalarRel (owners.emptyPayload call) target source call loc := by
  have empty : owners.emptyPayload call call = some [] := by simp [CallMap.emptyPayload]
  have kept : ∀ c payload t l, (owners.emptyPayload call) c = some payload →
      (t, l) ∈ payload → owners c = some payload := by
    intro c payload t l owned mem
    by_cases same : c = call
    · subst c
      rw [empty] at owned
      cases owned
      cases mem
    · simpa [CallMap.emptyPayload, same] using owned
  refine ⟨⟨related.heapDomain, related.blocks, related.nextTag, related.nextCall,
    related.calls, ?_, ?_, ?_⟩, ⟨empty, publicByte⟩⟩
  · intro l present
    rcases related.heap l present with pub | priv
    · exact Or.inl pub
    · rcases priv with localHeaplet | ⟨c, t, payload, heaplet, owned, mem⟩
      · exact Or.inr (Or.inl localHeaplet)
      · by_cases same : c = call
        · subst c
          rw [singleton] at owned
          cases owned
          have atByte : l = loc := congrArg Prod.snd (List.mem_singleton.mp mem)
          exact Or.inl (atByte.symm ▸ publicByte)
        · have otherTag : t ≠ tag := by
            intro eq
            subst t
            exact same (related.uniqueOwner c call payload [(tag, loc)] tag l loc
              owned singleton mem (by simp))
          exact Or.inr (Or.inr ⟨c, t, payload, ⟨otherTag, heaplet⟩,
            by simp [CallMap.emptyPayload, same, owned], mem⟩)
  · intro c payload owned
    by_cases same : c = call
    · subst c
      exact related.live call _ singleton
    · exact related.live c payload (by simpa [CallMap.emptyPayload, same] using owned)
  · intro c d p q t l r hc hd hl hr
    exact related.uniqueOwner c d p q t l r (kept c p t l hc hl) (kept d q t r hd hr) hl hr

private theorem stateRel_after_exit {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {sb tb : Sparse.Blocks}
    (related : StateRel scalarRel view owners target source)
    (token : owners call = some [])
    (blocks : BlocksEqual (source.calls.filter (· != call)) sb tb) :
    StateRel scalarRel view (owners.erase call)
      { target with blocks := tb, calls := target.calls.filter (· != call) }
      { source with blocks := sb, calls := source.calls.filter (· != call) } := by
  have kept : ∀ c payload, (owners.erase call) c = some payload →
      c ≠ call ∧ owners c = some payload := by
    intro c payload present
    by_cases same : c = call
    · simp [CallMap.erase, same] at present
    · exact ⟨same, by simpa [CallMap.erase, same] using present⟩
  refine ⟨related.heapDomain, blocks, related.nextTag, related.nextCall, ?_, ?_, ?_, ?_⟩
  · rw [related.calls]
  · intro loc present
    rcases related.heap loc present with pub | privateLoc
    · exact Or.inl pub
    · right
      rcases privateLoc with localHeaplet | ⟨c, tag, payload, heaplet, hOwner, ownsLoc⟩
      · exact Or.inl localHeaplet
      · right
        have other : c ≠ call := by
          intro h
          subst c
          rw [token] at hOwner
          cases hOwner
          cases ownsLoc
        exact ⟨c, tag, payload, heaplet, by simp [CallMap.erase, other, hOwner], ownsLoc⟩
  · intro c payload present
    obtain ⟨other, owned⟩ := kept c payload present
    exact List.mem_filter.mpr ⟨related.live c payload owned, by simp [other]⟩
  · intro c d p q t l r hc hd hl hr
    exact related.uniqueOwner c d p q t l r (kept c p hc).2 (kept d q hd).2 hl hr

theorem match_published_exit {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc : Location}
    (related : StateRel scalarRel view owners target source)
    (published : Published scalarRel owners target source call loc)
    (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) :
    (∃ target', Step target (exit call) (.inl afterExit) target') ∧
    ∀ {next target'}, Step target (exit call) next target' →
      next = .inl afterExit ∧
        ∃ source', Concurrent.LocalSteps Step 1 (.inl (exit call)) source (.inl afterExit) source' ∧
          StateRel scalarRel view (owners.erase call) target' source' ∧
          PublicAt scalarRel target'.heap source'.heap loc := by
  have tlive := related.live call [] published.token
  have slive : call ∈ source.calls := by simpa only [related.calls] using tlive
  have shape := activated_shape wf retag
  have sc := activated_cover shape
  have tc := target_covers related.blocks sc shape
  obtain ⟨sb, tb, runS, runT, post, _⟩ := endCall_match slive related.calls related.blocks sc shape
  rw [related.calls] at runT
  have sourceAccess := successful_access slive runS
  have targetAccess := successful_access tlive runT
  refine ⟨⟨_, step_exit_iff.mpr ⟨rfl, _, tb, tlive, tc, targetAccess, rfl⟩⟩, ?_⟩
  intro next target' step
  obtain ⟨rfl, plan, blocks, _, cover, access, rfl⟩ := step_exit_iff.mp step
  have same := accessAll_eq_of_covers cover tc access targetAccess
  subst blocks
  refine ⟨rfl, _, .cons (step_exit_iff.mpr ⟨rfl, _, sb, slive, sc, sourceAccess, rfl⟩) .refl,
    stateRel_after_exit related published.token post, published.publicByte⟩

theorem match_published_exit_in_pool {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {threadRel : Nat → Thread → Thread → Prop}
    {target source target' : Pool} {call : CallId} {tag : Tag} {loc : Location} {i : Nat}
    (related : PoolRel scalarRel view owners threadRel target source)
    (published : Published scalarRel owners target.state source.state call loc)
    (wf : Source.StateWF source.state)
    (retag : ActivatedRetag source.state call tag loc)
    (targetAt : target.threads[i]? = some (.inl (exit call)))
    (sourceAt : source.threads[i]? = some (.inl (exit call)))
    (continuation : threadRel i (.inl afterExit) (.inl afterExit))
    (step : Concurrent.PoolStep Step target i target') :
    ∃ source', Concurrent.PoolSteps Step source [i] source' ∧
      PoolRel scalarRel view (owners.erase call) threadRel target' source' := by
  cases step with
  | run lookup reduction =>
    have same := Sum.inl.inj (Option.some.inj (lookup.symm.trans targetAt))
    subst same
    obtain ⟨rfl, s', run, state, _⟩ :=
      (match_published_exit related.state published wf retag).2 reduction
    refine ⟨_, Concurrent.LocalSteps.toPool sourceAt run, ⟨state, ?_, ?_⟩⟩
    · simpa [Concurrent.Pool.replace] using related.length
    · intro j t s hasTarget hasSource
      by_cases selected : j = i
      · subst j
        obtain ⟨ht, _⟩ := List.getElem?_eq_some_iff.mp targetAt
        obtain ⟨hs, _⟩ := List.getElem?_eq_some_iff.mp sourceAt
        simp only [Concurrent.Pool.replace, List.getElem?_set_self ht, Option.some.injEq] at hasTarget
        simp only [Concurrent.Pool.replace, List.getElem?_set_self hs, Option.some.injEq] at hasSource
        subst t s
        exact continuation
      · simp only [Concurrent.Pool.replace, List.getElem?_set_ne (Ne.symm selected)] at hasTarget hasSource
        exact related.threads j t s hasTarget hasSource

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18
