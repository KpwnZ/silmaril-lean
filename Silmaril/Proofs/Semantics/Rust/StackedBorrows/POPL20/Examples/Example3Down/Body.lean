module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3Down.Defs
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Body
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The source writes 42 before the call, while the target retains its original
pointee scalar. After the call the first variant writes 42 on the target.
Both then pair the stores of 13 and finish with the empty call token.
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3Down

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3
  (commonBody afterAllocate sourceTail store intType refType)
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3Down
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (swapLast related_bound cell own_at own_absent own_cell_bound slot slotPlace unique
   pairedExact pairedLet pairedDeref pairedSlotAlloc pairedSlotWrite pairedSlotCopy
   pairedUniqueWrite overCall write_inv init_inv focus_safe)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down (protectorToken)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3
  (storeRes sourceStore targetStore pairedMutableFnEntry freeSlot)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private abbrev seq (lhs rhs : Expr) : Expr := .letE .anon lhs rhs
private abbrev bind (x : String) (lhs rhs : Expr) : Expr := .letE (.named x) lhs rhs
private abbrev poison : Result := .value [.poison]
private abbrev storeBudget (keepFirst : Bool) : Nat := if keepFirst then 4 else 0

private theorem finalStores {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {st : Scalar} {v : Value}
    (stack : t.calls = c :: calls) (rel : ✓ r → Res.ValueRel r v v) :
    LocalBody fs ft (FunctionPost calls) (storeRes r c slotId slotLoc id loc (.int 42) st) 0
      (seq (store (slotPlace slotLoc slotId) 13) (seq (.free (slotPlace slotLoc slotId)) (.value v)), s)
      (seq (store (slotPlace slotLoc slotId) 13) (seq (.free (slotPlace slotLoc slotId)) (.value v)), t) := by
  let x := slotPlace slotLoc slotId
  let rest := seq (.free x) (.value v)
  let val := Expr.value [.int 13]
  rw [storeRes, swapLast (r • protectorToken c id loc)]
  apply pairedSlotCopy (ctxS := [.deref intType, .writeL val, .letRhs .anon rest])
    (ctxT := [.deref intType, .writeL val, .letRhs .anon rest])
  apply pairedDeref (ctxS := [.writeL val, .letRhs .anon rest])
    (ctxT := [.writeL val, .letRhs .anon rest])
  rw [swapLast (r • protectorToken c id loc)]
  apply pairedUniqueWrite (ctxS := [.letRhs .anon rest]) (ctxT := [.letRhs .anon rest])
  intro _
  apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
  exact freeSlot stack rel

private theorem callWithOldTarget {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {st : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) :
    LocalBody fs ft (FunctionPost calls) (storeRes r c slotId slotLoc id loc (.int 42) st)
      (storeBudget keepFirst)
      (bind "v" (.call (.value [.fnPtr "f"]) [])
        (seq (store (slotPlace slotLoc slotId) 13)
          (seq (.free (slotPlace slotLoc slotId)) (.var "v"))), s)
      (targetTail keepFirst (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  apply overCall (ctxS := [.letRhs (.named "v") (seq (store x 13) (seq (.free x) (.var "v")))])
    (ctxT := [.letRhs (.named "v") (afterCall keepFirst x)]) lookups
  intro more value s' t' rel restored
  apply pairedLet (ctxS := []) (ctxT := []) (xs := .value value) (xt := .value value)
  rw [storeRes, swapLast, swapLast (r • protectorToken c id loc), swapLast r]
  have returned : ✓ (r • more) → Res.ValueRel (r • more) value value := by
    intro ok
    rw [comm'] at ok ⊢
    exact value_mono ok rel
  cases keepFirst
  · exact finalStores (restored.symm.trans stack) returned
  · apply targetStore (n := 0)
    exact finalStores (restored.symm.trans stack) returned

private theorem beginStores {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {ss st : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) :
    LocalBody fs ft (FunctionPost calls) (storeRes r c slotId slotLoc id loc ss st)
      (storeBudget keepFirst)
      (sourceTail (slotPlace slotLoc slotId), s) (targetTail keepFirst (slotPlace slotLoc slotId), t) := by
  apply sourceStore
  exact callWithOldTarget keepFirst lookups stack

private theorem storeRetag {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {old ss st : Scalar} (keepFirst : Bool)
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • slot slotId slotLoc old) • unique id loc ss st) (storeBudget keepFirst)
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
    LocalBody fs ft (FunctionPost calls) ((r • Res.callToken c ∅) • slot slotId slotLoc v) (storeBudget keepFirst)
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
    LocalBody fs ft (FunctionPost calls) (r • Res.callToken c ∅) (storeBudget keepFirst)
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
    LocalBody fs ft (FunctionPost t.calls) r (storeBudget keepFirst)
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
    LocalBody fs ft (FunctionPost t.calls) r (storeBudget keepFirst)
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
    SimModFun ex3_down_unopt (if keepFirst then ex3_down_opt_1 else ex3_down_opt_2) := by
  intro fs ft lookups r es et argsS argsT s t related subS subT
  have binders : (if keepFirst then ex3_down_opt_1 else ex3_down_opt_2).binders = [.named "i"] := by
    cases keepFirst <;> rfl
  have body : (if keepFirst then ex3_down_opt_1 else ex3_down_opt_2).body =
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
      | nil => exact ⟨storeBudget keepFirst, wrongSize keepFirst (by decide)⟩
      | cons v tail =>
        cases tail with
        | nil => exact ⟨storeBudget keepFirst, entry keepFirst lookups (value_refl_iff.mp value v (by simp))⟩
        | cons _ _ => exact ⟨storeBudget keepFirst, wrongSize keepFirst (by simp)⟩

theorem ex3_down_1_sim_fun : SimModFun ex3_down_unopt ex3_down_opt_1 := bodyVariant true

theorem ex3_down_2_sim_fun : SimModFun ex3_down_unopt ex3_down_opt_2 := bodyVariant false

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3Down
