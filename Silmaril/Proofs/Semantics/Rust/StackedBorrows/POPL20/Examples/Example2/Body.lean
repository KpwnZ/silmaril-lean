module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Retag
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Steps
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The optimized body takes the load before calling `f`. The call receives
the new tag in the persistent core of the caller resource. A successful
source read after the call recovers the recorded scalar from the heaplet.
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (OwnCall callOwned keepCall swapLast related_bound owns own_calls slot slot_live uniqueItem
  pairedExact pairedLet copy_head copy_exact copy_inv write_inv init_inv focus_safe leftSteps
  rightSame rightLet rightDeref)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy (call_inv)
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private abbrev seq (lhs rhs : Expr) : Expr := .letE .anon lhs rhs
private abbrev bind (x : String) (lhs rhs : Expr) : Expr := .letE (.named x) lhs rhs
private abbrev callF (arg : Expr) : Expr := .call (.value [.fnPtr "f"]) [arg]
private abbrev poison : Result := .value [.poison]
private abbrev load (place : Expr) : Expr := .copy (.deref (.copy place) intType)

/-- Call with a single evaluated argument. Public argument resources belong
to the core, so the continuation retains its original resource. -/
private theorem overCall {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {name : String} {s t : State} {r : Res} {n : Nat} {v : Value}
    (lookups : SimLocalFunsLookup fs ft) (argument : ✓ r → Res.ValueRel r v v)
    (resume : ∀ ret value s' t', t.calls = t'.calls →
      LocalBody fs ft post (r • ret) n (ctxS.plug (.value value), s') (ctxT.plug (.value value), t')) :
    LocalBody fs ft post r n
      (ctxS.plug (.call (.value [.fnPtr name]) [.value v]), s)
      (ctxT.plug (.call (.value [.fnPtr name]) [.value v]), t) := by
  apply LocalBody.intro
  intro safe frame world
  obtain ⟨out, after, step⟩ := focus_safe (ctx := ctxS) (e := .call (.value [.fnPtr name]) [.value v]) rfl safe
  let args := [Result.value v]
  obtain ⟨fn, values, body, lookup, argsEq, subst, _⟩ :=
    call_inv (name := name) (args := args) step
  have source := PureExprStep.call (heap := s.memory.heap) lookup subst
  obtain ⟨_, target⟩ := pure_progress lookups (heap_domain world) source
  have stepped := head_thread (.pure target)
  rw [← argsEq] at stepped
  refine ⟨.inr ⟨_, stepped.fill ctxT⟩, ?_, .inr
    ⟨ctxS, ctxT, name, args, args, s, r, core r, rfl, .refl, ?_, ?_, ?_⟩⟩
  · intro result found
    obtain ⟨_, impossible⟩ := (Context.plug_toResult_eq_some_iff ctxT _).mp found
    contradiction
  · rwa [op_core]
  · exact List.Forall₂.cons (value_core (argument (valid_local world.valid))) .nil
  · intro ret vs vt s' t' rel _ restored
    cases value_eq rel
    exact ⟨n, resume ret vs s' t' restored⟩

private theorem returnScalar {fs ft : FunctionEnv} {calls : ActiveCalls} {c : CallId}
    {r : Res} {n : Nat} {s t : State} {v : Scalar}
    (stack : t.calls = c :: calls) (token : OwnCall r c) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) r n (.value [v], s) (.value [v], t) := by
  apply LocalBody.intro
  intro _ _ world
  refine ⟨.inl ⟨_, rfl⟩, ?_, .inl ?_⟩
  · intro rt found
    have eq : some (Result.value [v]) = some rt := found
    cases eq
    have ok := valid_local world.valid
    exact ⟨.value [v], s, r, .refl, world, ⟨c, stack, token ok⟩, List.Forall₂.cons (rel ok) .nil⟩
  · intro out step
    have impossible := step.toResult_eq_none
    contradiction

private theorem slotFacts {frame r : Res} {s t : State}
    {slotLoc loc : Location} {slotId id : Nat} {v : Scalar}
    (world : Res.Wsat (frame • ((r • slot slotId slotLoc (.ptr loc (.tagged id))) •
      shared id loc v)) s t) :
    t.memory.heap[slotLoc]? = some (.ptr loc (.tagged id)) ∧
    s.memory.heap[slotLoc]? = some (.ptr loc (.tagged id)) ∧
    t.memory.stacks[slotLoc]? = some [uniqueItem slotId] := by
  rw [swapLast r, assoc'] at world
  exact slot_live world

private theorem freeSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar} {n : Nat}
    (stack : t.calls = c :: calls) (token : OwnCall r c) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) n
      (seq (.free (slotPlace slotLoc slotId)) (.value [v]), s)
      (seq (.free (slotPlace slotLoc slotId)) (.value [v]), t) := by
  rw [swapLast]
  apply pairedSlotFree (ctxS := [.letRhs .anon (.value [v])]) (ctxT := [.letRhs .anon (.value [v])])
  intro s' t' same
  apply pairedLet (ctxS := []) (ctxT := []) (xs := poison) (xt := poison)
  apply returnScalar (same.trans stack)
  · intro ok
    have active := keepCall (more := shared id loc v) token (valid_op_left ok)
    simpa only [Res.EndCallSat, own_calls] using active
  · intro ok
    exact scalar_mono ok (scalar_mono (valid_op_left ok) (rel (valid_op_left (valid_op_left ok))))

private theorem afterF {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (stack : t.calls = c :: calls) (token : OwnCall r c) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 0
      (bind "v" (load (slotPlace slotLoc slotId)) (seq (.free (slotPlace slotLoc slotId)) (.var "v")), s)
      (seq (.free (slotPlace slotLoc slotId)) (.value [v]), t) := by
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
  obtain ⟨_, _, copy⟩ := focus_safe (ctx := ctx) rfl safe'
  obtain ⟨_, _, _, _, _, access⟩ := copy_inv copy
  have w' := w
  rw [assoc'] at w'
  obtain ⟨_, live, oldStack, onStack, active⟩ := shared_live_of_read w' access
  have read : ThreadStep fs (.copy (.place loc (.tagged id) intType), s) (.value [v], s) :=
    shared_read live (w.stateRel.1.symm ▸ onStack) active w.sourceWf
  have bindV : ThreadStep fs (ctx.plug (.value [v]), s) (seq (.free x) (.value [v]), s) :=
    head_thread (.pure (.letE (.named "v") (.value [v]) rest))
  exact ⟨_, (beforeRead.tail (read.fill ctx)).tail bindV, rfl, freeSlot stack token rel⟩

private theorem callShared {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (token : OwnCall r c) (rel : ✓ r → Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 0
      (sourceTail (slotPlace slotLoc slotId), s)
      (seq (callF (.copy (slotPlace slotLoc slotId))) (seq (.free (slotPlace slotLoc slotId)) (.value [v])), t) := by
  let x := slotPlace slotLoc slotId
  let ptr := Scalar.ptr loc (.tagged id)
  let restS := bind "v" (load x) (seq (.free x) (.var "v"))
  let restT := seq (.free x) (.value [v])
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
    rw [swapLast, swapLast r]
    exact afterF (restored.symm.trans stack) (keepCall token)
      (fun ok => scalar_mono ok (rel (valid_op_left ok)))

private theorem hoist {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls)
    (token : OwnCall r c) (rel : ✓ r → Res.ScalarRel r v v)
    (active : ∃ stk, t.memory.stacks[loc]? = some stk ∧ id ∈ Res.activeSRO stk) :
    LocalBody fs ft (FunctionPost calls)
      ((r • slot slotId slotLoc (.ptr loc (.tagged id))) • shared id loc v) 4
      (sourceTail (slotPlace slotLoc slotId), s) (targetTail (slotPlace slotLoc slotId), t) := by
  let x := slotPlace slotLoc slotId
  let ptr := Scalar.ptr loc (.tagged id)
  let body := seq (callF (.copy x)) (seq (.free x) (.var "v"))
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
    obtain ⟨stk, atLoc, enabled⟩ := active
    have readValue {frame} (w : Res.Wsat (frame • ((r • slot slotId slotLoc ptr) • shared id loc v)) s t) :
        t.memory.heap[loc]? = some v := by
      have access := shared_access atLoc enabled
      rw [← w.stateRel.1, ← w.stateRel.2.2.1] at access
      rw [assoc'] at w
      exact (shared_live_of_read w access).1
    apply rightSame (ctx := ctx) (out := .value [v]) rfl
    · intro frame w
      exact shared_read (readValue w) atLoc enabled w.targetWf
    · intro frame w _ _ step
      exact shared_read_exact (readValue w) atLoc enabled step
    · apply rightLet (ctx := []) (v := .value [v])
      exact callShared lookups stack token rel

private theorem storeRetag {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId id : Nat}
    {s t : State} {r : Res} {slotLoc loc : Location} {old scalar : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c)
    (related : ✓ r → Res.ScalarRel r scalar scalar)
    (active : ∃ stk, t.memory.stacks[loc]? = some stk ∧ id ∈ Res.activeSRO stk) :
    LocalBody fs ft (FunctionPost calls) ((r • slot slotId slotLoc old) • shared id loc scalar) 4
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
    exact hoist lookups stack token related active

private theorem retagSlot {fs ft : FunctionEnv} {calls : ActiveCalls} {c slotId : Nat}
    {s t : State} {r : Res} {slotLoc : Location} {v : Scalar}
    (lookups : SimLocalFunsLookup fs ft) (stack : t.calls = c :: calls) (token : OwnCall r c)
    (publicValue : Res.ScalarRel r v v) :
    LocalBody fs ft (FunctionPost calls) (r • slot slotId slotLoc v) 4
      (afterAllocate (slotPlace slotLoc slotId) (sourceTail (slotPlace slotLoc slotId)), s)
      (afterAllocate (slotPlace slotLoc slotId) (targetTail (slotPlace slotLoc slotId)), t) := by
  let x := slotPlace slotLoc slotId
  let place : Result := .place slotLoc (.tagged slotId) refType
  let src := sourceTail x
  let tgt := targetTail x
  apply pairedLet (ctxS := [.letRhs .anon src]) (ctxT := [.letRhs .anon tgt])
    (xs := place) (xt := place)
  apply pairedSlotCopy (ctxS := [.retag (.ref false) intType .default, .writeR place, .letRhs .anon src])
    (ctxT := [.retag (.ref false) intType .default, .writeR place, .letRhs .anon tgt])
  apply pairedSharedRetag (ctxS := [.writeR place, .letRhs .anon src])
    (ctxT := [.writeR place, .letRhs .anon tgt])
  · intro frame world
    exact scalar_frame world.valid (scalar_mono (valid_local world.valid) publicValue)
  · intro loc id scalar extra s' t' same related active
    rw [swapLast r]
    apply storeRetag lookups (same.trans stack) (keepCall token) _ active
    intro ok
    exact scalar_frame ok related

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

theorem ex2_sim_body : SimModFun ex2_unopt ex2_opt := by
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

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2
