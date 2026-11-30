module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Retag
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The literal Example 1 body simulation. Source safety recovers the private
reborrow after each unknown call. The target reads before `g` and the source
reads after `g`.
-/


public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private abbrev seq (lhs rhs : Expr) : Expr := .letE .anon lhs rhs
private abbrev bind (x : String) (lhs rhs : Expr) : Expr := .letE (.named x) lhs rhs
private abbrev nullary (name : String) : Expr := .call (.value [.fnPtr name]) []
private abbrev v42 : Expr := .value [.int 42]
private abbrev poison : Result := .value [.poison]
private abbrev load (place : Expr) : Expr := .copy (.deref (.copy place) intType)

private abbrev OwnCall (r : Res) (c : CallId) : Prop := ✓ r → Res.EndCallSat r c

private theorem callOwned {r : Res} {c : CallId} : OwnCall (r • Res.callToken c ∅) c := by
  intro ok
  rw [comm'] at ok ⊢
  exact Res.call_lookup_op_left ok (get?_singleton_eq rfl)

private theorem keepCall {r more : Res} {c : CallId} (own : OwnCall r c) : OwnCall (r • more) c :=
  fun ok => Res.call_lookup_op_left ok (own (valid_op_left ok))

private theorem swapLast (a b c : Res) : (a • b) • c = (a • c) • b := by
  simp only [← assoc']
  rw [comm' (x := b) (y := c)]

private theorem slotFacts {frame r : Res} {s t : State}
    {slotLoc loc : Location} {slotId id : Nat} {ss st : Scalar}
    (world : Res.Wsat (frame • ((r • slot slotId slotLoc (.ptr loc (.tagged id))) •
      unique id loc ss st)) s t) :
    t.memory.heap[slotLoc]? = some (.ptr loc (.tagged id)) ∧
    s.memory.heap[slotLoc]? = some (.ptr loc (.tagged id)) ∧
    t.memory.stacks[slotLoc]? = some [uniqueItem slotId] := by
  rw [swapLast r, assoc'] at world
  exact slot_live world

private theorem uniqueFacts {frame r : Res} {s t : State}
    {loc : Location} {id : Nat} {ss st : Scalar}
    (world : Res.Wsat (frame • (r • unique id loc ss st)) s t)
    (head : ∃ pro tail, t.memory.stacks[loc]? = some (uniqueItem id pro :: tail)) :
    t.memory.heap[loc]? = some st := by
  rw [assoc'] at world
  obtain ⟨pro, tail, stack⟩ := head
  have own := own_at (kind := .unique) (h := cell loc ss st) (own_absent (by intro h; cases h) world.valid)
  exact (own_cell world own ⟨_, .unique, pro, stack, by simp [uniqueItem], by decide⟩).1

private theorem related_bound {r : Res} {s t : State} {v : Scalar}
    (w : Res.Wsat r s t) (rel : Res.ScalarRel r v v) : ValueTagsIncluded [v] t.nextTag := by
  intro loc tag mem
  obtain rfl := List.mem_singleton.mp mem
  cases tag with
  | untagged => trivial
  | tagged id =>
    obtain ⟨h, got⟩ := rel.2.2
    exact (w.tagInv id .publicTag h got).1

private theorem afterG {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location}
    (stack : t.calls = c :: calls) (token : OwnCall r c) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • unique id loc (.int 42) (.int 42)) 0
      (bind "v" (load (slotPlace slotLoc slotId)) (seq (.free (slotPlace slotLoc slotId)) (.var "v")), s)
      (seq (.free (slotPlace slotLoc slotId)) v42, t) := by
  let x := slotPlace slotLoc slotId
  let pointer := Scalar.ptr loc (.tagged id)
  let rest := seq (.free x) (.var "v")
  let ctx : Context := [.letRhs (.named "v") rest]
  apply leftSteps
  intro safe frame w
  obtain ⟨_, hs, slotStack⟩ := slotFacts w
  have copySlot : ThreadStep fs (.copy x, s) (.value [pointer], s) :=
    copy_head rfl hs (w.stateRel.1.symm ▸ slotStack) w.sourceWf
  have deref : ThreadStep fs (.deref (.value [pointer]) intType, s)
      (.place loc (.tagged id) intType, s) := head_thread (.pure (.deref ..))
  have first := copySlot.fill [.deref intType, .copy, .letRhs (.named "v") rest]
  have second := deref.fill [.copy, .letRhs (.named "v") rest]
  have beforeRead : ThreadStep.RTC fs
      (bind "v" (load x) rest, s) (ctx.plug (.copy (.place loc (.tagged id) intType)), s) :=
    Relation.ReflTransGen.tail (.single first) second
  have safe' : NeverStuck fs (ctx.plug (.copy (.place loc (.tagged id) intType)), s) :=
    fun next path => safe next (beforeRead.trans path)
  obtain ⟨out, after, copy⟩ := focus_safe (ctx := ctx) rfl safe'
  obtain ⟨_, stacks, _, _, _, access⟩ := copy_inv copy
  have w' := w
  rw [assoc'] at w'
  obtain ⟨_, live, pro, tail, head⟩ := unique_live w' access
  have read : ThreadStep fs (.copy (.place loc (.tagged id) intType), s) (v42, s) :=
    copy_head rfl live (w.stateRel.1.symm ▸ head) w.sourceWf
  have bindV : ThreadStep fs (ctx.plug v42, s) (seq (.free x) v42, s) :=
    head_thread (.pure (.letE (.named "v") (.value [.int 42]) rest))
  refine ⟨(seq (.free x) v42, s), (beforeRead.tail (read.fill ctx)).tail bindV, rfl, ?_⟩
  rw [swapLast]
  apply pairedSlotFree (ctxS := [.letRhs .anon v42]) (ctxT := [.letRhs .anon v42])
  intro s' t' same
  apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
  refine finish (same.trans stack) ?_
  intro ok
  have ok' := valid_op_left ok
  have ret := keepCall (more := unique id loc (.int 42) (.int 42)) token ok'
  simpa only [Res.EndCallSat, own_calls] using ret

private theorem callG {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • unique id loc (.int 42) (.int 42)) 0
      (sourceTail (slotPlace slotLoc slotId), s)
      (seq (nullary "g") (seq (.free (slotPlace slotLoc slotId)) v42), t) := by
  let x := slotPlace slotLoc slotId
  let restS := bind "v" (load x) (seq (.free x) (.var "v"))
  let restT := seq (.free x) v42
  apply overCall (ctxS := [.letRhs .anon restS]) (ctxT := [.letRhs .anon restT]) lookups
  intro more v s' t' _ restored
  apply pairedLet (ctxS := []) (ctxT := []) (xs := .value v) (xt := .value v)
  rw [swapLast, swapLast r]
  exact afterG (restored.symm.trans stack) (keepCall token)

private theorem hoist {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c)
    (head : ∃ pro tail, t.memory.stacks[loc]? = some (uniqueItem id pro :: tail)) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • unique id loc (.int 42) (.int 42)) 4
      (sourceTail (slotPlace slotLoc slotId), s) (targetTail (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  let ptr := Scalar.ptr loc (.tagged id)
  let body := seq (nullary "g") (seq (.free x) (.var "v"))
  let ctx : Context := [.letRhs (.named "v") body]
  apply rightSame (ctx := [.deref intType, .copy, .letRhs (.named "v") body])
    (out := .value [ptr]) rfl
  · intro frame w
    obtain ⟨ht, _, stk⟩ := slotFacts w
    exact copy_head rfl ht stk w.targetWf
  · intro frame w _ _ step
    obtain ⟨ht, _, stk⟩ := slotFacts w
    exact copy_exact rfl ht stk step
  · apply rightDeref (ctx := [.copy, .letRhs (.named "v") body])
    apply rightSame (ctx := ctx) (out := v42) rfl
    · intro frame w
      obtain ⟨pro, tail, stk⟩ := head
      exact copy_head rfl (uniqueFacts w ⟨pro, tail, stk⟩) stk w.targetWf
    · intro frame w _ _ step
      obtain ⟨pro, tail, stk⟩ := head
      exact copy_exact rfl (uniqueFacts w ⟨pro, tail, stk⟩) stk step
    · apply rightLet (ctx := []) (v := .value [.int 42])
      exact callG lookups stack token

private theorem afterF {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {ss st : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • unique id loc ss st) 4
      (seq (.write (.deref (.copy (slotPlace slotLoc slotId)) intType) v42)
        (sourceTail (slotPlace slotLoc slotId)), s)
      (seq (.write (.deref (.copy (slotPlace slotLoc slotId)) intType) v42)
        (targetTail (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  let ptr := Scalar.ptr loc (.tagged id)
  let srcTail := sourceTail x
  let tgtTail := targetTail x
  rw [swapLast]
  apply pairedSlotCopy (ctxS := [.deref intType, .writeL v42, .letRhs .anon srcTail])
    (ctxT := [.deref intType, .writeL v42, .letRhs .anon tgtTail])
  apply pairedDeref (ctxS := [.writeL v42, .letRhs .anon srcTail])
    (ctxT := [.writeL v42, .letRhs .anon tgtTail])
  rw [swapLast]
  apply pairedUniqueWrite (ctxS := [.letRhs .anon srcTail]) (ctxT := [.letRhs .anon tgtTail])
  intro head
  apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
  exact hoist lookups stack token head

private theorem callF {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {ss st : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • unique id loc ss st) 4
      (seq (nullary "f") (seq (.write (.deref (.copy (slotPlace slotLoc slotId)) intType) v42)
        (sourceTail (slotPlace slotLoc slotId))), s)
      (seq (nullary "f") (seq (.write (.deref (.copy (slotPlace slotLoc slotId)) intType) v42)
        (targetTail (slotPlace slotLoc slotId))), t) := by
  let x := slotPlace slotLoc slotId
  let wr : Expr := .write (.deref (.copy x) intType) v42
  apply overCall (ctxS := [.letRhs .anon (seq wr (sourceTail x))])
    (ctxT := [.letRhs .anon (seq wr (targetTail x))]) lookups
  intro more v s' t' _ restored
  apply pairedLet (ctxS := []) (ctxT := []) (xs := .value v) (xt := .value v)
  rw [swapLast, swapLast r]
  exact afterF lookups (restored.symm.trans stack) (keepCall token)

private theorem storeRetag {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {ss st v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc v) • unique id loc ss st) 4
      (seq (.write (slotPlace slotLoc slotId) (.value [.ptr loc (.tagged id)]))
        (seq (nullary "f") (seq (.write (.deref (.copy (slotPlace slotLoc slotId)) intType) v42)
          (sourceTail (slotPlace slotLoc slotId)))), s)
      (seq (.write (slotPlace slotLoc slotId) (.value [.ptr loc (.tagged id)]))
        (seq (nullary "f") (seq (.write (.deref (.copy (slotPlace slotLoc slotId)) intType) v42)
          (targetTail (slotPlace slotLoc slotId)))), t) := by
  let x := slotPlace slotLoc slotId
  let wr : Expr := .write (.deref (.copy x) intType) v42
  let src := seq (nullary "f") (seq wr (sourceTail x))
  let tgt := seq (nullary "f") (seq wr (targetTail x))
  rw [swapLast]
  apply pairedSlotWrite (ctxS := [.letRhs .anon src]) (ctxT := [.letRhs .anon tgt])
  · intro frame world
    rw [swapLast r, assoc'] at world
    have own := own_at (kind := .unique) (h := cell loc ss st)
      (own_absent (by intro h; cases h) world.valid)
    have bound := own_cell_bound world own
    intro base tag mem
    have eq := List.mem_singleton.mp mem
    cases eq
    exact bound
  · apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
    rw [swapLast]
    exact callF lookups stack token

private theorem retagSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId : Nat}
    {s t : State} {r : Res} {slotLoc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c)
    (publicValue : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) (r • slot slotId slotLoc v) 4
      (afterAllocate (slotPlace slotLoc slotId) (sourceTail (slotPlace slotLoc slotId)), s)
      (afterAllocate (slotPlace slotLoc slotId) (targetTail (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  let wr : Expr := .write (.deref (.copy x) intType) v42
  let src := seq (nullary "f") (seq wr (sourceTail x))
  let tgt := seq (nullary "f") (seq wr (targetTail x))
  let place : Result := .place slotLoc (.tagged slotId) refType
  apply pairedLet (ctxS := [.letRhs .anon src]) (ctxT := [.letRhs .anon tgt])
    (xs := place) (xt := place)
  apply pairedSlotCopy (ctxS := [.retag (.ref true) intType .default, .writeR place, .letRhs .anon src])
    (ctxT := [.retag (.ref true) intType .default, .writeR place, .letRhs .anon tgt])
  apply pairedRetag (ctxS := [.writeR place, .letRhs .anon src])
    (ctxT := [.writeR place, .letRhs .anon tgt])
  · intro frame world
    exact scalar_frame world.valid (scalar_mono (valid_local world.valid) publicValue)
  · intro loc id ss st s' t' same
    exact storeRetag lookups (same.trans stack) token

private theorem initialized {fs ft : FunctionEnv} {calls : ActiveCalls} {c : Nat}
    {s t : State} {r : Res} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (token : OwnCall r c) (rel : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) r 4
      (commonBody (.value [v]) (.var "x") (sourceTail (.var "x")), s)
      (commonBody (.value [v]) (.var "x") (targetTail (.var "x")), t) := by
  let restS := afterAllocate (.var "x") (sourceTail (.var "x"))
  let restT := afterAllocate (.var "x") (targetTail (.var "x"))
  let store := seq (.write (.var "x") (.value [v])) (.var "x")
  apply pairedSlotAlloc (ctxS := [.letRhs (.named "x") store, .letRhs (.named "x") restS])
    (ctxT := [.letRhs (.named "x") store, .letRhs (.named "x") restT])
  intro loc id s' t' same
  let x := slotPlace loc id
  let place : Result := .place loc (.tagged id) refType
  apply pairedLet (ctxS := [.letRhs (.named "x") restS]) (ctxT := [.letRhs (.named "x") restT])
    (xs := place) (xt := place)
  apply pairedSlotWrite (ctxS := [.letRhs .anon x, .letRhs (.named "x") restS])
    (ctxT := [.letRhs .anon x, .letRhs (.named "x") restT])
  · intro frame w
    exact related_bound w (scalar_frame w.valid (scalar_mono (valid_local w.valid) rel))
  · apply pairedLet (ctxS := [.letRhs (.named "x") restS])
      (ctxT := [.letRhs (.named "x") restT]) (xs := poison) (xt := poison)
    apply pairedLet (ctxS := []) (ctxT := []) (xs := place) (xt := place)
    exact retagSlot lookups (same.trans stack) token rel

private theorem entry {fs ft : FunctionEnv} {r : Res} {s t : State} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (rel : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost t.calls) r 4
      (.initCall (commonBody (.value [v]) (.var "x") (sourceTail (.var "x"))), s)
      (.initCall (commonBody (.value [v]) (.var "x") (targetTail (.var "x"))), t) := by
  apply pairedExact (ctxS := []) (ctxT := []) rfl rfl
  intro frame w _
  have w' := Res.wsat_initCall w
  rw [← assoc'] at w'
  refine ⟨_, _, _, _, _, head_thread (.memory (.initCall _ .initCall)),
    head_thread (.memory (.initCall _ .initCall)), fun _ _ step => init_inv step, w', ?_⟩
  apply initialized lookups rfl callOwned
  exact scalar_mono (valid_local w'.valid) rel

private theorem wrongSize {fs ft : FunctionEnv} {r : Res} {s t : State} {v : Value}
    (wrong : v.length ≠ 1) :
    LocalBody fs ft (FunctionPost t.calls) r 4
      (.initCall (commonBody (.value v) (.var "x") (sourceTail (.var "x"))), s)
      (.initCall (commonBody (.value v) (.var "x") (targetTail (.var "x"))), t) := by
  apply LocalBody.intro
  intro safe _ _
  let rest := afterAllocate (.var "x") (sourceTail (.var "x"))
  let store := seq (.write (.var "x") (.value v)) (.var "x")
  let s' := s.initCall.2
  let loc : Location := ⟨s'.memory.heap.freshBlock, 0⟩
  let id := s'.nextTag
  let m := s'.memory.initializeAllocation loc 1 id
  let after : State := ⟨m, s'.calls, id + 1, s'.nextCall⟩
  let place : Result := .place loc (.tagged id) refType
  have init : ThreadStep fs
      (.initCall (commonBody (.value v) (.var "x") (sourceTail (.var "x"))), s)
      (commonBody (.value v) (.var "x") (sourceTail (.var "x")), s') :=
    head_thread (.memory (.initCall _ .initCall))
  have alloc : ThreadStep fs (.alloc refType, s') (place.toExpr, after) :=
    head_thread (.memory (.alloc (.alloc refType m (initializeAllocation_cells s'.memory loc 1 id))))
  have bindX : ThreadStep fs (bind "x" place.toExpr store, after)
      (seq (.write place.toExpr (.value v)) place.toExpr, after) :=
    head_thread (.pure (.letE (.named "x") place store))
  let ctx : Context := [.letRhs .anon place.toExpr, .letRhs (.named "x") rest]
  have path : ThreadStep.RTC fs
      (.initCall (commonBody (.value v) (.var "x") (sourceTail (.var "x"))), s)
      (ctx.plug (.write place.toExpr (.value v)), after) :=
    ((Relation.ReflTransGen.single init).tail
      (alloc.fill [.letRhs (.named "x") store, .letRhs (.named "x") rest])).tail
      (bindX.fill [.letRhs (.named "x") rest])
  have safe' : NeverStuck fs (ctx.plug (.write place.toExpr (.value v)), after) :=
    fun next more => safe next (path.trans more)
  obtain ⟨_, _, step⟩ := focus_safe (ctx := ctx) rfl safe'
  obtain ⟨_, _, _, _, length⟩ := write_inv step
  exact (wrong length).elim

theorem ex1_sim_fun : SimModFun ex1_unopt ex1_opt := by
  intro fs ft lookups r es et argsS argsT s t related subS subT
  cases related with
  | nil => contradiction
  | @cons vs vt ss st value rest =>
    cases ss with
    | cons _ _ => contradiction
    | nil =>
      cases rest
      cases value_eq value
      change some (commonBody (.value vs) (.var "x") (sourceTail (.var "x"))) = some es at subS
      change some (commonBody (.value vs) (.var "x") (targetTail (.var "x"))) = some et at subT
      obtain rfl := Option.some.inj subS
      obtain rfl := Option.some.inj subT
      cases vs with
      | nil => exact ⟨4, wrongSize (by decide)⟩
      | cons v tail =>
        cases tail with
        | nil => exact ⟨4, entry lookups (value_refl_iff.mp value v (by simp))⟩
        | cons _ _ => exact ⟨4, wrongSize (by simp)⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
