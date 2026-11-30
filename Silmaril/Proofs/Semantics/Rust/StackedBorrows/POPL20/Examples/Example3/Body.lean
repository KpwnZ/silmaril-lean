module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Defs
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Store
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Retag
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Body
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
Both frozen variants call with source value 42 and target value 13 in the
protected cell. After return the source writes 13, allowing the caller to
clear the logical protector and return the callee's related value.
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (swapLast related_bound cell owns own_at own_absent own_cell_bound slot slotPlace unique
   pairedExact pairedLet pairedDeref pairedSlotAlloc pairedSlotWrite pairedSlotCopy
   pairedUniqueWrite pairedSlotFree overCall write_inv init_inv focus_safe)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down (protectorToken callLast call_at)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private abbrev seq (lhs rhs : Expr) : Expr := .letE .anon lhs rhs
private abbrev bind (x : String) (lhs rhs : Expr) : Expr := .letE (.named x) lhs rhs
private abbrev callF : Expr := .call (.value [.fnPtr "f"]) []
private abbrev poison : Result := .value [.poison]
private abbrev freeVar (x : Expr) : Expr := seq (.free x) (.var "v")
private abbrev sourceCall (x : Expr) : Expr := bind "v" callF (seq (store x 13) (freeVar x))
private abbrev targetCall (x : Expr) : Expr := bind "v" callF (freeVar x)

private theorem cleanupReturn {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {loc : Location} {v : Value}
    (stack : t.calls = c :: calls) (rel : ✓ r → Res.ValueRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • unique id loc (.int 13) (.int 13)) • owns slotId .local ∅) 0
      (.value v, s) (.value v, t) := by
  apply LocalBody.intro
  intro _ frame world
  refine ⟨.inl ⟨_, rfl⟩, ?_, .inl ?_⟩
  · intro rt found
    have eq : some (Result.value v) = some rt := found
    cases eq
    have live := world
    rw [swapLast (r • protectorToken c id loc), moveToken] at live
    obtain ⟨ht, hs, _, _⟩ := protected_unique_live live
    have w := world
    rw [callLast] at w
    have next := clear_unique_protector w (fun st lookup => by
      rw [ht] at lookup
      cases lookup
      exact ⟨.int 13, hs, rfl⟩)
    rw [← callLast] at next
    have ok := valid_local next.valid
    have mid := valid_op_left ok
    have base := valid_op_left mid
    have token : Res.EndCallSat _ c := Res.call_lookup_op_left ok
      (Res.call_lookup_op_left mid (call_at base))
    have ret := value_mono ok (value_mono mid (value_mono base (rel (valid_op_left base))))
    exact ⟨.value v, s, _, .refl, next, ⟨c, stack, token⟩, ret⟩
  · intro out step
    have impossible := step.toResult_eq_none
    contradiction

private theorem freeSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Value}
    (stack : t.calls = c :: calls) (rel : ✓ r → Res.ValueRel r v v) :
    LocalBody fs ft (FunctionPost calls) (storeRes r c slotId slotLoc id loc (.int 13) (.int 13)) 0
      (seq (.free (slotPlace slotLoc slotId)) (.value v), s)
      (seq (.free (slotPlace slotLoc slotId)) (.value v), t) := by
  rw [storeRes, swapLast (r • protectorToken c id loc)]
  apply pairedSlotFree (ctxS := [.letRhs .anon (.value v)]) (ctxT := [.letRhs .anon (.value v)])
  intro s' t' same
  apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
  exact cleanupReturn (same.trans stack) rel

private theorem callWithSplitHeap {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) :
    LocalBody fs ft (FunctionPost calls) (storeRes r c slotId slotLoc id loc (.int 42) (.int 13)) 0
      (sourceCall (slotPlace slotLoc slotId), s) (targetCall (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  apply overCall (ctxS := [.letRhs (.named "v") (seq (store x 13) (freeVar x))])
    (ctxT := [.letRhs (.named "v") (freeVar x)]) lookups
  intro more value s' t' rel restored
  apply pairedLet (ctxS := []) (ctxT := []) (xs := .value value) (xt := .value value)
  rw [swapLast, swapLast (r • protectorToken c id loc), swapLast r]
  apply sourceStore
  exact freeSlot (restored.symm.trans stack) (fun ok => by
    rw [comm'] at ok ⊢
    exact value_mono ok rel)

private theorem beginStores {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {ss st : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) :
    LocalBody fs ft (FunctionPost calls) (storeRes r c slotId slotLoc id loc ss st) 4
      (sourceTail (slotPlace slotLoc slotId), s) (targetTail keepFirst (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  cases keepFirst with
  | false =>
    apply sourceStore
    apply targetStore (n := 0)
    exact callWithSplitHeap lookups stack
  | true =>
    let restS := sourceCall x
    let restT := seq (store x 13) (targetCall x)
    let val := Expr.value [.int 42]
    rw [storeRes, swapLast (r • protectorToken c id loc)]
    apply pairedSlotCopy (ctxS := [.deref intType, .writeL val, .letRhs .anon restS])
      (ctxT := [.deref intType, .writeL val, .letRhs .anon restT])
    apply pairedDeref (ctxS := [.writeL val, .letRhs .anon restS])
      (ctxT := [.writeL val, .letRhs .anon restT])
    rw [swapLast (r • protectorToken c id loc)]
    apply pairedUniqueWrite (ctxS := [.letRhs .anon restS]) (ctxT := [.letRhs .anon restT])
    intro _
    apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
    apply targetStore (n := 0)
    exact callWithSplitHeap lookups stack

private theorem storeRetag {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {old ss st : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • slot slotId slotLoc old) • unique id loc ss st) 4
      (seq (.write (slotPlace slotLoc slotId) (.value [.ptr loc (.tagged id)]))
        (sourceTail (slotPlace slotLoc slotId)), s)
      (seq (.write (slotPlace slotLoc slotId) (.value [.ptr loc (.tagged id)]))
        (targetTail keepFirst (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  rw [swapLast (r • protectorToken c id loc)]
  apply pairedSlotWrite (ctxS := [.letRhs .anon (sourceTail x)])
    (ctxT := [.letRhs .anon (targetTail keepFirst x)])
  · intro _ w
    rw [swapLast (r • protectorToken c id loc), assoc'] at w
    have own := own_at (kind := .unique) (h := cell loc ss st)
      (own_absent (by intro h; cases h) w.valid)
    have bound := own_cell_bound w own
    intro base tag mem
    cases List.mem_singleton.mp mem
    exact bound
  · apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
    rw [swapLast (r • protectorToken c id loc)]
    exact beginStores keepFirst lookups stack

private theorem retagSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId : Nat}
    {s t : State} {r : Res} {slotLoc : Location} {v : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (publicValue : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) ((r • Res.callToken c ∅) • slot slotId slotLoc v) 4
      (afterAllocate (slotPlace slotLoc slotId) (sourceTail (slotPlace slotLoc slotId)), s)
      (afterAllocate (slotPlace slotLoc slotId) (targetTail keepFirst (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  let place : Result := .place slotLoc (.tagged slotId) refType
  let src := sourceTail x
  let tgt := targetTail keepFirst x
  apply pairedLet (ctxS := [.letRhs .anon src]) (ctxT := [.letRhs .anon tgt])
    (xs := place) (xt := place)
  apply pairedSlotCopy (ctxS := [.retag (.ref true) intType .fnEntry, .writeR place, .letRhs .anon src])
    (ctxT := [.retag (.ref true) intType .fnEntry, .writeR place, .letRhs .anon tgt])
  rw [swapLast r]
  apply pairedMutableFnEntry (ctxS := [.writeR place, .letRhs .anon src])
    (ctxT := [.writeR place, .letRhs .anon tgt]) stack
  · intro _ w
    have ok := valid_local w.valid
    exact scalar_frame w.valid (scalar_mono ok (scalar_mono (valid_op_left ok) publicValue))
  · intro loc id ss st s' t' same
    rw [swapLast r]
    exact storeRetag keepFirst lookups (same.trans stack)

private theorem initialized {fs ft : FunctionEnv} {calls : ActiveCalls} {c : Nat}
    {s t : State} {r : Res} {v : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (rel : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) (r • Res.callToken c ∅) 4
      (commonBody (.value [v]) (.var "x") (sourceTail (.var "x")), s)
      (commonBody (.value [v]) (.var "x") (targetTail keepFirst (.var "x")), t) := by
  let restS := afterAllocate (.var "x") (sourceTail (.var "x"))
  let restT := afterAllocate (.var "x") (targetTail keepFirst (.var "x"))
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
    have ok := valid_local w.valid
    exact related_bound w (scalar_frame w.valid (scalar_mono ok (scalar_mono (valid_op_left ok) rel)))
  · apply pairedLet (ctxS := [.letRhs (.named "x") restS])
      (ctxT := [.letRhs (.named "x") restT]) (xs := poison) (xt := poison)
    apply pairedLet (ctxS := []) (ctxT := []) (xs := place) (xt := place)
    have sub : (Binder.named "x").subst place restT = afterAllocate x (targetTail keepFirst x) := by
      cases keepFirst <;> rfl
    rw [sub]
    exact retagSlot keepFirst lookups (same.trans stack) rel

private theorem entry {fs ft : FunctionEnv} {r : Res} {s t : State} {v : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (rel : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost t.calls) r 4
      (.initCall (commonBody (.value [v]) (.var "x") (sourceTail (.var "x"))), s)
      (.initCall (commonBody (.value [v]) (.var "x") (targetTail keepFirst (.var "x"))), t) := by
  apply pairedExact (ctxS := []) (ctxT := []) rfl rfl
  intro frame w _
  have w' := Res.wsat_initCall w
  rw [← assoc'] at w'
  refine ⟨_, _, _, _, _, head_thread (.memory (.initCall _ .initCall)),
    head_thread (.memory (.initCall _ .initCall)), fun _ _ step => init_inv step, w', ?_⟩
  exact initialized keepFirst lookups rfl rel

private theorem wrongSize {fs ft : FunctionEnv} {r : Res} {s t : State} {v : Value}
    (keepFirst : Bool) (wrong : v.length ≠ 1) :
    LocalBody fs ft (FunctionPost t.calls) r 4
      (.initCall (commonBody (.value v) (.var "x") (sourceTail (.var "x"))), s)
      (.initCall (commonBody (.value v) (.var "x") (targetTail keepFirst (.var "x"))), t) := by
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


private theorem bodyVariant (keepFirst : Bool) :
    SimModFun ex3_unopt (if keepFirst then ex3_opt_1 else ex3_opt_2) := by
  intro fs ft lookups r es et argsS argsT s t related subS subT
  have binders : (if keepFirst then ex3_opt_1 else ex3_opt_2).binders = [.named "i"] := by
    cases keepFirst <;> rfl
  have body : (if keepFirst then ex3_opt_1 else ex3_opt_2).body =
      commonBody (.var "i") (.var "x") (targetTail keepFirst (.var "x")) := by
    cases keepFirst <;> rfl
  rw [binders, body] at subT
  cases related with
  | nil => contradiction
  | @cons vs vt ss st value rest =>
    cases ss with
    | cons _ _ => contradiction
    | nil =>
      cases rest
      cases value_eq value
      change some (commonBody (.value vs) (.var "x") (sourceTail (.var "x"))) = some es at subS
      have sub : Expr.substArgs [.named "i"] [vs]
          (commonBody (.var "i") (.var "x") (targetTail keepFirst (.var "x"))) =
          some (commonBody (.value vs) (.var "x") (targetTail keepFirst (.var "x"))) := by
        cases keepFirst <;> rfl
      rw [sub] at subT
      obtain rfl := Option.some.inj subS
      obtain rfl := Option.some.inj subT
      cases vs with
      | nil => exact ⟨4, wrongSize keepFirst (by decide)⟩
      | cons v tail =>
        cases tail with
        | nil => exact ⟨4, entry keepFirst lookups (value_refl_iff.mp value v (by simp))⟩
        | cons _ _ => exact ⟨4, wrongSize keepFirst (by simp)⟩

theorem ex3_1_sim_fun : SimModFun ex3_unopt ex3_opt_1 := bodyVariant true

theorem ex3_2_sim_fun : SimModFun ex3_unopt ex3_opt_2 := bodyVariant false

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3
