module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Retag
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Body
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The caller reads the protected cell on the source before the call and on the
target after it. The latter read comes from the retained call invariant.
Returning the common scalar restores the empty call token after the slot free.
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2Down
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (swapLast related_bound owns slot pairedExact pairedLet copy_head copy_exact
   write_inv init_inv focus_safe leftSteps rightSame rightLet rightDeref)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2
  (slotPlace pairedSlotAlloc pairedSlotWrite pairedSlotCopy pairedSlotFree
   shared shared_pointer shared_read overCall slotFacts)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private abbrev seq (lhs rhs : Expr) : Expr := .letE .anon lhs rhs
private abbrev bind (x : String) (lhs rhs : Expr) : Expr := .letE (.named x) lhs rhs
private abbrev callF (arg : Expr) : Expr := .call (.value [.fnPtr "f"]) [arg]
private abbrev poison : Result := .value [.poison]
private abbrev load (place : Expr) : Expr := .copy (.deref (.copy place) intType)

private theorem callLast (frame r token h slotRes : Res) :
    frame • (((r • token) • h) • slotRes) = (((frame • r) • h) • slotRes) • token := by
  rw [assoc', assoc', assoc', swapLast (frame • r), swapLast ((frame • r) • h)]

private theorem cleanupReturn {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id n : Nat}
    {s t : State} {r : Res} {loc : Location} {v : Scalar}
    (stack : t.calls = c :: calls) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • shared id loc v) • owns slotId .local ∅) n
      (.value [v], s) (.value [v], t) := by
  apply LocalBody.intro
  intro _ frame world
  refine ⟨.inl ⟨_, rfl⟩, ?_, .inl ?_⟩
  · intro rt found
    have eq : some (Result.value [v]) = some rt := found
    cases eq
    have w := world
    rw [callLast] at w
    have valid := w.valid
    have pub := public_op_right (valid_op_left (valid_op_left valid)) (shared_pointer id loc v).2.2
    have pub := public_op_left (valid_op_left valid) pub
    have pub := public_op_left valid pub
    have next := clear_protector w pub
    rw [← callLast] at next
    have ok := valid_local next.valid
    have mid := valid_op_left ok
    have base := valid_op_left mid
    have token : Res.EndCallSat _ c := Res.call_lookup_op_left ok
      (Res.call_lookup_op_left mid (call_at base))
    have stored := scalar_mono base (rel (valid_op_left base))
    have result := scalar_mono ok (scalar_mono mid stored)
    exact ⟨.value [v], s, _, .refl, next, ⟨c, stack, token⟩, List.Forall₂.cons result .nil⟩
  · intro out step
    have impossible := step.toResult_eq_none
    contradiction

private theorem freeSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (stack : t.calls = c :: calls) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 0
      (seq (.free (slotPlace slotLoc slotId)) (.value [v]), s)
      (seq (.free (slotPlace slotLoc slotId)) (.value [v]), t) := by
  rw [swapLast]
  apply pairedSlotFree (ctxS := [.letRhs .anon (.value [v])]) (ctxT := [.letRhs .anon (.value [v])])
  intro s' t' same
  apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
  exact cleanupReturn (same.trans stack) rel

private theorem frameProtected {frame r : Res} {s t : State} {c slotId id : Nat}
    {slotLoc loc : Location} {v : Scalar}
    (w : Res.Wsat (frame • (((r • protectorToken c id loc) •
      slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v)) s t) :
    Res.Wsat ((((frame • r) • slot slotId slotLoc (.ptr loc (.tagged id))) •
      protectorToken c id loc) • shared id loc v) s t := by
  rwa [assoc', assoc', assoc', swapLast (frame • r)] at w

private theorem afterF {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (stack : t.calls = c :: calls) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 4
      (seq (.free (slotPlace slotLoc slotId)) (.value [v]), s)
      (bind "v" (load (slotPlace slotLoc slotId)) (seq (.free (slotPlace slotLoc slotId)) (.var "v")), t) := by
  let x := slotPlace slotLoc slotId
  let ptr := Scalar.ptr loc (.tagged id)
  let body := seq (.free x) (.var "v")
  let ctx : Context := [.letRhs (.named "v") body]
  apply rightSame (ctx := [.deref intType, .copy, .letRhs (.named "v") body])
    (out := .value [ptr]) rfl
  · intro _ w
    obtain ⟨ht, _, stk⟩ := slotFacts w
    exact copy_head rfl ht stk w.targetWf
  · intro _ w _ _ step
    obtain ⟨ht, _, stk⟩ := slotFacts w
    exact copy_exact rfl ht stk step
  · apply rightDeref (ctx := [.copy, .letRhs (.named "v") body])
    apply rightSame (ctx := ctx) (out := .value [v]) rfl
    · exact fun _ w => protected_target_read (frameProtected w)
    · exact fun _ w _ _ step => protected_target_exact (frameProtected w) step
    · apply rightLet (ctx := []) (v := .value [v])
      exact freeSlot stack rel

private theorem callShared {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 4
      (seq (callF (.copy (slotPlace slotLoc slotId))) (seq (.free (slotPlace slotLoc slotId)) (.value [v])), s)
      (targetTail (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  let restS := seq (.free x) (.value [v])
  let restT := bind "v" (load x) (seq (.free x) (.var "v"))
  let callee := Result.value [.fnPtr "f"]
  let ctxS : Context := [.callR callee [] [], .letRhs .anon restS]
  let ctxT : Context := [.callR callee [] [], .letRhs .anon restT]
  rw [swapLast]
  apply pairedSlotCopy (ctxS := ctxS) (ctxT := ctxT)
  rw [swapLast]
  apply overCall (ctxS := [.letRhs .anon restS]) (ctxT := [.letRhs .anon restT]) lookups
  · intro ok
    exact List.Forall₂.cons (scalar_frame ok (shared_pointer id loc v)) .nil
  · intro more value s' t' restored
    apply pairedLet (ctxS := []) (ctxT := []) (xs := .value value) (xt := .value value)
    rw [swapLast, swapLast (r • protectorToken c id loc), swapLast r]
    exact afterF (restored.symm.trans stack)
      (fun ok => scalar_mono ok (rel (valid_op_left ok)))

private theorem sink {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      (((r • protectorToken c id loc) • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 4
      (sourceTail (slotPlace slotLoc slotId), s) (targetTail (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  let pointer := Scalar.ptr loc (.tagged id)
  let rest := seq (callF (.copy x)) (seq (.free x) (.var "v"))
  let ctx : Context := [.letRhs (.named "v") rest]
  apply leftSteps
  intro _ _ w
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
  obtain ⟨_, live, _, onStack, active⟩ := protected_live (frameProtected w)
  have read : ThreadStep fs (.copy (.place loc (.tagged id) intType), s) (.value [v], s) :=
    shared_read live (w.stateRel.1.symm ▸ onStack) active w.sourceWf
  have bindV : ThreadStep fs (ctx.plug (.value [v]), s)
      (seq (callF (.copy x)) (seq (.free x) (.value [v])), s) :=
    head_thread (.pure (.letE (.named "v") (.value [v]) rest))
  exact ⟨_, (beforeRead.tail (read.fill ctx)).tail bindV, rfl, callShared lookups stack rel⟩

private theorem storeRetag {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {old scalar : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (related : ✓ r → Res.ScalarRel r scalar scalar) :
    LocalBody fs ft (FunctionPost calls) (((r • protectorToken c id loc) • slot slotId slotLoc old) • shared id loc scalar) 4
      (seq (.write (slotPlace slotLoc slotId) (.value [.ptr loc (.tagged id)]))
        (sourceTail (slotPlace slotLoc slotId)), s)
      (seq (.write (slotPlace slotLoc slotId) (.value [.ptr loc (.tagged id)]))
        (targetTail (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  rw [swapLast]
  apply pairedSlotWrite (ctxS := [.letRhs .anon (sourceTail x)]) (ctxT := [.letRhs .anon (targetTail x)])
  · intro frame w
    rw [assoc', assoc'] at w
    have ptr := scalar_frame (valid_op_left w.valid) (shared_pointer id loc scalar)
    exact related_bound w (scalar_mono w.valid ptr)
  · apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
    rw [swapLast]
    exact sink lookups stack related

private theorem retagSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId : Nat}
    {s t : State} {r : Res} {slotLoc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (publicValue : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) ((r • Res.callToken c ∅) • slot slotId slotLoc v) 4
      (afterAllocate (slotPlace slotLoc slotId) (sourceTail (slotPlace slotLoc slotId)), s)
      (afterAllocate (slotPlace slotLoc slotId) (targetTail (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  let place : Result := .place slotLoc (.tagged slotId) refType
  let src := sourceTail x
  let tgt := targetTail x
  apply pairedLet (ctxS := [.letRhs .anon src]) (ctxT := [.letRhs .anon tgt])
    (xs := place) (xt := place)
  apply pairedSlotCopy (ctxS := [.retag (.ref false) intType .fnEntry, .writeR place, .letRhs .anon src])
    (ctxT := [.retag (.ref false) intType .fnEntry, .writeR place, .letRhs .anon tgt])
  rw [swapLast r]
  apply pairedFnEntry (ctxS := [.writeR place, .letRhs .anon src])
    (ctxT := [.writeR place, .letRhs .anon tgt]) stack
  · intro frame world
    have ok := valid_local world.valid
    exact scalar_frame world.valid (scalar_mono ok (scalar_mono (valid_op_left ok) publicValue))
  · intro loc id scalar extra s' t' same related
    rw [swapLast r, swapLast (r • extra)]
    exact storeRetag lookups (same.trans stack) (fun ok => scalar_frame ok related)

private theorem initialized {fs ft : FunctionEnv} {calls : ActiveCalls} {c : Nat}
    {s t : State} {r : Res} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (rel : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) (r • Res.callToken c ∅) 4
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
    have ok := valid_local w.valid
    exact related_bound w (scalar_frame w.valid (scalar_mono ok (scalar_mono (valid_op_left ok) rel)))
  · apply pairedLet (ctxS := [.letRhs (.named "x") restS])
      (ctxT := [.letRhs (.named "x") restT]) (xs := poison) (xt := poison)
    apply pairedLet (ctxS := []) (ctxT := []) (xs := place) (xt := place)
    exact retagSlot lookups (same.trans stack) rel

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
  exact initialized lookups rfl rel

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

theorem ex2_down_sim_fun : SimModFun ex2_down_unopt ex2_down_opt := by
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

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down
