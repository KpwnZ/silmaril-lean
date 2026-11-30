module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.World
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Reduction
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.World

/-!
Allocation, access and deallocation for the stack slot, and the write through
the private mutable reborrow.
-/


@[expose] public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

@[simp] theorem shift_zero (loc : Location) : loc.shift 0 = loc := by
  cases loc
  simp [Location.shift]

@[simp] theorem range_one (loc : Location) : loc.range 1 = [loc] := by
  simp [Location.range, List.range_succ]

def uniqueItem (id : Nat) (pro : Option CallId := none) : Item := ⟨.unique, .tagged id, pro⟩

abbrev slot (id : Nat) (loc : Location) (v : Scalar) : Res := owns id .local (cell loc v v)

abbrev unique (id : Nat) (loc : Location) (ss st : Scalar) : Res := owns id .unique (cell loc ss st)

abbrev slotPlace (loc : Location) (id : Nat) : Expr := .place loc (.tagged id) (.reference (.ref true) (.fixedSize 1))

theorem access_head {s : State} {loc : Location} {id : Nat} {pro : Option CallId} {tail : Stack}
    (head : s.memory.stacks[loc]? = some (uniqueItem id pro :: tail)) (kind : AccessKind) :
    memoryAccess s.memory.stacks loc 1 kind (.tagged id) s.calls = some s.memory.stacks := by
  have alter : s.memory.stacks.alter loc (fun _ => some (uniqueItem id pro :: tail)) = s.memory.stacks := by
    apply Std.ExtHashMap.ext_getElem?
    intro l
    by_cases eq : l = loc
    · subst l
      simp [head]
    · rw [Std.ExtHashMap.getElem?_alter]
      simp [Ne.symm eq]
  cases kind <;>
    simp [memoryAccess, forEach, head, access1, findGranting, Item.matches, uniqueItem,
      Permission.grants, splitWrite]
  all_goals exact alter

theorem copy_head {fs : FunctionEnv} {s : State} {loc : Location} {id : Nat} {ty : PointeeType}
    {v : Scalar} {tail : Stack} {pro : Option CallId}
    (size : ty.size = 1)
    (heap : s.memory.heap[loc]? = some v) (head : s.memory.stacks[loc]? = some (uniqueItem id pro :: tail))
    (wf : s.Wf) :
    ThreadStep fs (.copy (.place loc (.tagged id) ty), s) (.value [v], s) := by
  have read : readMem s.memory.heap loc ty.size = some [v] := by simp [size, readMem, heap]
  have access := size ▸ access_head head .read
  have h : MemoryHeadStep (Body := Expr) s (.copy loc (.tagged id) ty) (.copy loc (.tagged id) ty [v])
      {s with memory := {s.memory with stacks := s.memory.stacks}} (.value [v]) :=
    .copy read access (readMem_tagsIncluded wf read)
  cases s
  cases ‹Memory›
  exact head_thread (.memory h)

theorem copy_exact {fs : FunctionEnv} {s : State} {loc : Location} {id : Nat} {ty : PointeeType}
    {v : Scalar} {tail : Stack} {pro : Option CallId} {out : Expr} {s' : State}
    (size : ty.size = 1)
    (heap : s.memory.heap[loc]? = some v) (head : s.memory.stacks[loc]? = some (uniqueItem id pro :: tail))
    (step : ThreadStep fs (.copy (.place loc (.tagged id) ty), s) (out, s')) :
    out = .value [v] ∧ s' = s := by
  obtain ⟨vs, stacks, rfl, rfl, read, access⟩ := copy_inv step
  rw [size, access_head head .read] at access
  cases access
  have same : vs = [v] := by simpa [size, readMem, heap] using read.symm
  subst vs
  cases s
  cases ‹Memory›
  exact ⟨rfl, rfl⟩

theorem slot_live {r : Res} {s t : State} {loc : Location} {id : Nat} {v : Scalar}
    (w : Res.Wsat (r • slot id loc v) s t) :
    t.memory.heap[loc]? = some v ∧ s.memory.heap[loc]? = some v ∧
      t.memory.stacks[loc]? = some [uniqueItem id] := by
  have lookup := own_at (kind := .local) (h := cell loc v v) (own_absent ((fun h => nomatch h) : Res.TagKind.local ≠ .publicTag) w.valid)
  exact own_cell w lookup trivial

/-- A successful read or write exposes an enabled item in the access stack.
For a fresh mutable reborrow the world then forces that item to be the head,
and recovers the private scalar on both sides. -/
theorem unique_live {r : Res} {s t : State} {loc : Location} {id : Nat} {ss st : Scalar}
    {kind : AccessKind} {stacks : Stacks}
    (w : Res.Wsat (r • unique id loc ss st) s t)
    (access : memoryAccess s.memory.stacks loc 1 kind (.tagged id) s.calls = some stacks) :
    t.memory.heap[loc]? = some st ∧ s.memory.heap[loc]? = some ss ∧
      ∃ pro tail, t.memory.stacks[loc]? = some (uniqueItem id pro :: tail) := by
  rw [w.stateRel.1, w.stateRel.2.2.1] at access
  obtain ⟨stack, _, _, found, _, above, grantor, below, ⟨shape, grants, _⟩, _, _⟩ :=
    (memoryAccess_eq_some_iff.mp access).1 0 (by decide)
  simp only [Int.natCast_zero, shift_zero] at found
  have grantTag := of_decide_eq_true (Bool.and_eq_true_iff.mp grants).1
  have enabled : grantor.permission ≠ .disabled := by
    intro eq
    simp [Item.matches, eq, Permission.grants] at grants
  have mem : grantor ∈ stack := by simp [shape]
  obtain ⟨p, tag, pro⟩ := grantor
  change tag = .tagged id at grantTag
  subst tag
  have absent := own_absent ((fun h => nomatch h) : Res.TagKind.unique ≠ .publicTag) w.valid
  exact own_cell w (own_at absent) ⟨stack, p, pro, found, mem, enabled⟩

private theorem write_at (h : Heap) (loc : Location) (v : Scalar) :
    (writeMem h loc [v])[loc]? = some v := by
  simpa using (writeMem_inside (heap := h) (base := loc) (value := [v]) (i := 0) (by simp))

private theorem write_off {h : Heap} {loc l : Location} (v : Scalar) (ne : l ≠ loc) :
    (writeMem h loc [v])[l]? = h[l]? :=
  writeMem_outside (by simpa using ne)

def written (s : State) (loc : Location) (v : Scalar) : State :=
  {s with memory := ⟨writeMem s.memory.heap loc [v], s.memory.stacks⟩}

private theorem write_head {s : State} {loc : Location} {id : Nat} {ty : PointeeType} {old v : Scalar}
    {pro : Option CallId} {tail : Stack} (size : ty.size = 1)
    (live : s.memory.heap[loc]? = some old) (head : s.memory.stacks[loc]? = some (uniqueItem id pro :: tail))
    (bound : ValueTagsIncluded [v] s.nextTag) :
    MemoryHeadStep (Body := Expr) s (.write loc (.tagged id) ty [v])
      (.write loc (.tagged id) ty [v]) (written s loc v) (.value [.poison]) := by
  refine .write size.symm (fun i hi => ?_) (size ▸ access_head head .write) bound
  have zero : i = 0 := by simpa using hi
  subst i
  simp [live]

private theorem write_exact {fs : FunctionEnv} {s : State} {loc : Location} {id : Nat}
    {ty : PointeeType} {v : Scalar} {pro : Option CallId} {tail : Stack} {out : Expr} {s' : State}
    (size : ty.size = 1) (head : s.memory.stacks[loc]? = some (uniqueItem id pro :: tail))
    (step : ThreadStep fs (.write (.place loc (.tagged id) ty) (.value [v]), s) (out, s')) :
    out = .value [.poison] ∧ s' = written s loc v := by
  obtain ⟨stacks, rfl, rfl, access, _⟩ := write_inv step
  rw [size, access_head head .write] at access
  cases access
  exact ⟨rfl, rfl⟩

private theorem other_cell_impossible {r : Res} {s t : State} {loc : Location} {id other : Nat}
    {p : Option CallId} {tail : Stack} {k : Res.TagKind} {h : Res.HeapletR} {a b : Scalar}
    (w : Res.Wsat r s t) (head : t.memory.stacks[loc]? = some (uniqueItem id p :: tail))
    (ne : other ≠ id) (lookup : get? r.1 other = some (k.encode, h))
    (agree : get? h loc = some (toAgree (DiscreteO.mk (a, b))))
    (pre : Res.TagInvPre k other loc t) : False := by
  have post := ((w.tagInv other k h lookup).2 loc a b agree pre).2.2
  cases k with
  | «local» =>
    change t.memory.stacks[loc]? = some [uniqueItem other] at post
    rw [head] at post
    have same := List.cons.inj (Option.some.inj post)
    exact ne (Tag.tagged.inj (congrArg Item.tag same.1)).symm
  | unique =>
    obtain ⟨pro, tl, got⟩ := post
    rw [head] at got
    have same := Option.some.inj got
    have eq := List.cons.inj same
    exact ne (Tag.tagged.inj (congrArg Item.tag eq.1)).symm
  | publicTag =>
    obtain ⟨stack, got, onTop⟩ := post
    rw [head] at got
    cases got
    simp [Res.activeSRO, uniqueItem, taggedIds] at onTop

private theorem slot_priv {r : Res} {id : Nat} {loc : Location} {v : Scalar}
    (valid : ✓ (r • slot id loc v)) : Res.PrivateLoc (r • slot id loc v) loc id := by
  have absent := own_absent ((fun h => nomatch h) : Res.TagKind.local ≠ .publicTag) valid
  exact ⟨.local, _, own_at absent, by rw [get?_singleton_eq rfl]; rfl, .inl rfl⟩

private theorem write_world {r : Res} {s t : State} {loc : Location} {id : Nat}
    {kind : Res.TagKind} {ss st v : Scalar} {pro : Option CallId} {tail : Stack}
    (priv : kind ≠ .publicTag)
    (world : Res.Wsat (r • owns id kind (cell loc ss st)) s t)
    (head : t.memory.stacks[loc]? = some (uniqueItem id pro :: tail))
    (wfS : (written s loc v).Wf) (wfT : (written t loc v).Wf)
    (post : Res.TagInvPost kind id loc t)
    (visible : kind = .local ∨ Res.ScalarRel (r • owns id kind (cell loc v v)) v v) :
    Res.Wsat (r • owns id kind (cell loc v v)) (written s loc v) (written t loc v) := by
  have absent := own_absent priv world.valid
  refine replace_cell priv world wfS wfT
    ⟨world.stateRel.1, world.stateRel.2.1, world.stateRel.2.2.1, world.stateRel.2.2.2.1⟩
    rfl rfl (valid_cell _ _ _) (fun _ ne => ⟨write_off _ ne, write_off _ ne, rfl⟩)
    ?_ ?_ (fun item stack _ got mem => ⟨stack, got, mem⟩) ?_
  · intro i ne k h lookup a b agree pre
    exact (other_cell_impossible world head ne ((own_off absent ne.symm).trans lookup) agree pre).elim
  · intro l a b lookup _
    obtain ⟨rfl, rfl, rfl⟩ := cell_at lookup
    exact ⟨write_at _ _ _, write_at _ _ _, post⟩
  · intro _
    rcases visible with rfl | publicValue
    · right
      exact ⟨id, slot_priv (own_valid (valid_op_left world.valid) (valid_cell loc v v) absent)⟩
    · left
      intro val found
      change (writeMem t.memory.heap loc [v])[loc]? = some val at found
      rw [write_at] at found
      cases found
      exact ⟨v, write_at _ _ _, publicValue⟩

theorem pairedSlotWrite {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {old v : Scalar}
    (bounded : ∀ frame, Res.Wsat (frame • (r • slot id loc old)) s t →
      ValueTagsIncluded [v] t.nextTag)
    (cont : LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.value [.poison]), written s loc v) (ctxT.plug (.value [.poison]), written t loc v)) :
    LocalBody fs ft post (r • slot id loc old) n
      (ctxS.plug (.write (slotPlace loc id) (.value [v])), s)
      (ctxT.plug (.write (slotPlace loc id) (.value [v])), t) := by
  apply pairedExact rfl rfl
  intro frame w _
  have w' := w
  rw [assoc'] at w'
  obtain ⟨ht, hs, head⟩ := slot_live w'
  have bound := bounded frame w
  have stS : MemoryHeadStep (Body := Expr) s
      (.write loc (.tagged id) (.reference (.ref true) (.fixedSize 1)) [v]) _ (written s loc v) (.value [.poison]) :=
    write_head rfl hs (w.stateRel.1.symm ▸ head) (w.stateRel.2.1.symm ▸ bound)
  have stT := write_head (ty := .reference (.ref true) (.fixedSize 1)) rfl ht head bound
  have next := write_world (by intro h; cases h) w' head
    (stS.preserves_wf w.sourceWf) (stT.preserves_wf w.targetWf) head (.inl rfl)
  rw [← assoc'] at next
  exact ⟨_, _, _, _, _, head_thread (.memory stS), head_thread (.memory stT),
    fun _ _ step => write_exact rfl head step, next, cont⟩

theorem pairedUniqueWrite {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {ss st : Scalar} {z : Int}
    (cont : (∃ pro tail, t.memory.stacks[loc]? = some (uniqueItem id pro :: tail)) →
      LocalBody fs ft post (r • unique id loc (.int z) (.int z)) n
        (ctxS.plug (.value [.poison]), written s loc (.int z))
        (ctxT.plug (.value [.poison]), written t loc (.int z))) :
    LocalBody fs ft post (r • unique id loc ss st) n
      (ctxS.plug (.write (.place loc (.tagged id) (.fixedSize 1)) (.value [.int z])), s)
      (ctxT.plug (.write (.place loc (.tagged id) (.fixedSize 1)) (.value [.int z])), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨srcOut, srcNext, step⟩
  obtain ⟨stacks, _, _, access, _⟩ := write_inv step
  have w' := w
  rw [assoc'] at w'
  obtain ⟨ht, hs, pro, tail, head⟩ := unique_live w' access
  have bound (s : State) : ValueTagsIncluded [.int z] s.nextTag := by
    simp [ValueTagsIncluded]
  have stS := write_head (ty := .fixedSize 1) rfl hs (w.stateRel.1.symm ▸ head) (bound s)
  have stT := write_head (ty := .fixedSize 1) rfl ht head (bound t)
  have next := write_world (by intro h; cases h) w' head
    (stS.preserves_wf w.sourceWf) (stT.preserves_wf w.targetWf) ⟨pro, tail, head⟩ (.inr rfl)
  rw [← assoc'] at next
  exact ⟨_, _, _, _, _, head_thread (.memory stS), head_thread (.memory stT),
    fun _ _ step => write_exact rfl head step, next, cont ⟨pro, tail, head⟩⟩

theorem pairedSlotCopy {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {v : Scalar}
    (cont : LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.value [v]), s) (ctxT.plug (.value [v]), t)) :
    LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.copy (slotPlace loc id)), s) (ctxT.plug (.copy (slotPlace loc id)), t) := by
  apply pairedExact rfl rfl
  intro frame w _
  have w' := w
  rw [assoc'] at w'
  obtain ⟨ht, hs, head⟩ := slot_live w'
  exact ⟨_, _, _, _, _, copy_head rfl hs (w.stateRel.1.symm ▸ head) w.sourceWf,
    copy_head rfl ht head w.targetWf, fun _ _ step => copy_exact rfl ht head step, w, cont⟩

theorem pairedSlotAlloc {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n : Nat}
    (cont : ∀ loc id s' t', t'.calls = t.calls →
      LocalBody fs ft post (r • slot id loc .poison) n
        (ctxS.plug (slotPlace loc id), s') (ctxT.plug (slotPlace loc id), t')) :
    LocalBody fs ft post r n (ctxS.plug (.alloc (.reference (.ref true) (.fixedSize 1))), s)
      (ctxT.plug (.alloc (.reference (.ref true) (.fixedSize 1))), t) := by
  apply pairedExact rfl rfl
  intro frame world _
  let loc : Location := ⟨t.memory.heap.freshBlock, 0⟩
  let id := t.nextTag
  let ty := PointeeType.reference (.ref true) (.fixedSize 1)
  let sm := s.memory.initializeAllocation ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag
  let tm := t.memory.initializeAllocation loc ty.size id
  have scells := initializeAllocation_cells s.memory ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag
  have tcells := initializeAllocation_cells t.memory loc ty.size id
  have source : LifecycleStep s (.alloc loc (.tagged id) ty)
      ⟨sm, s.calls, s.nextTag + 1, s.nextCall⟩ := by
    dsimp only [loc, id]
    rw [← fresh_block world, ← world.stateRel.2.1]
    exact .alloc ty sm scells
  have target : LifecycleStep t (.alloc loc (.tagged id) ty)
      ⟨tm, t.calls, t.nextTag + 1, t.nextCall⟩ := .alloc ty tm tcells
  have world' := wsat_alloc world scells tcells
  have inside : loc ∈ loc.range ty.size := by
    change loc ∈ loc.range 1
    simp
  have hs : sm.heap[loc]? = some .poison := by
    have cell := (scells loc).1
    rw [fresh_block world] at cell
    rw [ite_eq_left inside] at cell
    have eq : sm = s.memory.initializeAllocation loc ty.size s.nextTag := by
      dsimp only [sm, loc]
      rw [fresh_block world]
    exact congrArg (fun m : Memory => m.heap[loc]?) eq |>.trans cell
  have ht : tm.heap[loc]? = some .poison := by
    have h := (tcells loc).1
    rwa [ite_eq_left inside] at h
  have stack : tm.stacks[loc]? = some [uniqueItem id] := by
    have h := (tcells loc).2
    rwa [ite_eq_left inside] at h
  have newWorld := add_cell (kind := .local) world' (nextTag_absent world)
    (Nat.lt_succ_self _) hs ht stack
  rw [← assoc'] at newWorld
  refine ⟨_, _, _, _, _, head_thread (.memory (.alloc source)), head_thread (.memory (.alloc target)),
    ?_, newWorld, cont loc id _ _ rfl⟩
  intro out after step
  obtain ⟨mem, rfl, rfl, cells⟩ := alloc_inv step
  have heaps : mem.heap = tm.heap := by
    apply Std.ExtHashMap.ext_getElem?
    intro l
    exact ((cells l).1).trans ((tcells l).1).symm
  have stacksEq : mem.stacks = tm.stacks := by
    apply Std.ExtHashMap.ext_getElem?
    intro l
    exact ((cells l).2).trans ((tcells l).2).symm
  have mem_ext {a b : Memory} (heaps : a.heap = b.heap) (stacks : a.stacks = b.stacks) : a = b := by
    cases a
    cases b
    cases heaps
    cases stacks
    rfl
  have eq := mem_ext heaps stacksEq
  exact ⟨rfl, by rw [eq]⟩

theorem pairedSlotFree {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {v : Scalar}
    (cont : ∀ s' t', t'.calls = t.calls →
      LocalBody fs ft post (r • owns id .local ∅) n
        (ctxS.plug (.value [.poison]), s') (ctxT.plug (.value [.poison]), t')) :
    LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.free (slotPlace loc id)), s) (ctxT.plug (.free (slotPlace loc id)), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨out, after, source⟩
  obtain ⟨stacks, rfl, rfl, access, block⟩ := free_inv source
  let ty := PointeeType.reference (.ref true) (.fixedSize 1)
  have targetBlock (l : Location) (eq : l.block = loc.block) :
      (t.memory.heap[l]?).isSome ↔ l ∈ loc.range ty.size :=
    (heap_domain w l).symm.trans (block l eq)
  have accessT := access
  rw [w.stateRel.1, w.stateRel.2.2.1] at accessT
  have stS := MemoryHeadStep.free (Body := Expr) block access
  have stT := MemoryHeadStep.free (Body := Expr) targetBlock accessT
  have w' := w
  rw [assoc'] at w'
  have head := (slot_live w').2.2
  have absent := own_absent ((fun h => nomatch h) : Res.TagKind.local ≠ .publicTag) w'.valid
  obtain ⟨edited, outside⟩ := memoryDeallocated_eq_some_iff.mp accessT
  obtain ⟨_, _, removed, _, _⟩ := edited 0 (by decide)
  simp only [Int.natCast_zero, shift_zero] at removed
  have next := replace_cell (by intro h; cases h) w'
    (stS.preserves_wf w.sourceWf) (stT.preserves_wf w.targetWf)
    ⟨rfl, w.stateRel.2.1, w.stateRel.2.2.1, w.stateRel.2.2.2.1⟩ rfl rfl
    (new := ∅) Heap.valid_empty
    (fun l ne => by
      have off : l ∉ loc.range ty.size := by simpa [ty, PointeeType.size] using ne
      exact ⟨freeMem_lookup.trans (ite_eq_right off), freeMem_lookup.trans (ite_eq_right off), outside l off⟩)
    (by
      intro i ne k h lookup a b agree pre
      cases k with
      | «local» =>
        exact (other_cell_impossible w' head ne
          ((own_off absent ne.symm).trans lookup) agree trivial).elim
      | unique | publicTag =>
        obtain ⟨_, _, _, found, _, _⟩ := pre
        change stacks[loc]? = _ at found
        rw [removed] at found
        contradiction)
    (by intro l a b lookup; rw [get?_empty] at lookup; contradiction)
    (by
      intro item stack active got mem
      rw [head] at got
      cases got
      have eq := List.mem_singleton.mp mem
      subst item
      simp [Item.isProtected, uniqueItem] at active)
    (by
      intro live
      change ((freeMem t.memory.heap loc ty.size)[loc]?).isSome at live
      simp [freeMem_lookup, ty, PointeeType.size] at live)
  rw [← assoc'] at next
  refine ⟨_, _, _, _, _, source, head_thread (.memory stT), ?_, next, cont _ _ rfl⟩
  intro out' after' step
  obtain ⟨stacks', rfl, rfl, access', _⟩ := free_inv step
  rw [accessT] at access'
  cases access'
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
