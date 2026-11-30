module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Defs
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.ProtectedWrite
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The store evaluates the private slot and dereferences the resulting pointer
before doing the protected write. A source-only prefix can change its heap
and resource. Each target-only step spends one unit of the simulation index.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (swapLast slot slotPlace unique uniqueItem slot_live written copy_head copy_exact
   rightSame rightDeref rightStep rightLet)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down (protectorToken)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

abbrev storeRes (r : Res) (c slotId : Nat) (slotLoc : Location) (id : Nat)
    (loc : Location) (ss st : Scalar) : Res :=
  ((r • protectorToken c id loc) • slot slotId slotLoc (.ptr loc (.tagged id))) • unique id loc ss st

private theorem moveToken (frame r token slotRes heaplet : Res) :
    frame • (((r • token) • slotRes) • heaplet) =
      ((((frame • r) • slotRes) • token) • heaplet) := by
  rw [assoc', assoc', assoc', swapLast (frame • r)]

private theorem slotFacts {frame r : Res} {s t : State} {c slotId id : Nat}
    {slotLoc loc : Location} {ss st : Scalar}
    (w : Res.Wsat (frame • storeRes r c slotId slotLoc id loc ss st) s t) :
    t.memory.heap[slotLoc]? = some (.ptr loc (.tagged id)) ∧
    s.memory.heap[slotLoc]? = some (.ptr loc (.tagged id)) ∧
    t.memory.stacks[slotLoc]? = some [uniqueItem slotId] := by
  rw [storeRes, swapLast (r • protectorToken c id loc), assoc'] at w
  exact slot_live w

private theorem leftUpdate {fs ft : FunctionEnv} {post : LocalPost} {src tgt : ThreadConfig}
    {r : Res} {n : Nat}
    (advance : ∀ frame, Res.Wsat (frame • r) src.2 tgt.2 →
      ∃ src' r', ThreadStep.RTC fs src src' ∧ Res.Wsat (frame • r') src'.2 tgt.2 ∧
        LocalBody fs ft post r' n src' tgt) :
    LocalBody fs ft post r n src tgt := by
  apply LocalBody.intro
  intro safe frame world
  obtain ⟨src', r', path, w, next⟩ := advance frame world
  cases next with
  | intro clauses =>
    obtain ⟨avail, ret, branch⟩ := clauses (fun stop rest => safe stop (path.trans rest)) frame w
    refine ⟨avail, ?_, ?_⟩
    · intro rt returned
      obtain ⟨rs, state, doneRes, finish, w, post⟩ := ret rt returned
      exact ⟨rs, state, doneRes, path.trans finish, w, post⟩
    · rcases branch with ordinary | call
      · left
        intro tgt' step
        obtain ⟨src'', nextRes, n', progress, nextWorld, body⟩ := ordinary tgt' step
        rcases progress with moves | ⟨lt, rfl⟩
        · exact ⟨src'', nextRes, n', .inl (moves.trans_right path), nextWorld, body⟩
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with rfl | moves
          · exact ⟨_, nextRes, n', .inr ⟨lt, rfl⟩, nextWorld, body⟩
          · exact ⟨_, nextRes, n', .inl moves, nextWorld, body⟩
      · right
        obtain ⟨ks, kt, name, argsS, argsT, state, rc, ra, eq, pre, w, args, resume⟩ := call
        exact ⟨ks, kt, name, argsS, argsT, state, rc, ra, eq, path.trans pre, w, args, resume⟩

theorem sourceStore {fs ft : FunctionEnv} {post : LocalPost} {s : State} {tgt : ThreadConfig}
    {r : Res} {n c slotId id : Nat} {slotLoc loc : Location} {ss st : Scalar} {z : Int} {rest : Expr}
    (cont : LocalBody fs ft post (storeRes r c slotId slotLoc id loc (.int z) st) n
      (rest, written s loc (.int z)) tgt) :
    LocalBody fs ft post (storeRes r c slotId slotLoc id loc ss st) n
      (.letE .anon (store (slotPlace slotLoc slotId) z) rest, s) tgt := by
  apply leftUpdate
  intro frame w
  obtain ⟨_, hs, slotStack⟩ := slotFacts w
  let x := slotPlace slotLoc slotId
  let val := Expr.value [.int z]
  let p := Expr.place loc (.tagged id) intType
  let ctx : Context := [.letRhs .anon rest]
  have cp : ThreadStep fs (.copy x, s) (.value [.ptr loc (.tagged id)], s) :=
    copy_head rfl hs (w.stateRel.1.symm ▸ slotStack) w.sourceWf
  have deref : ThreadStep fs (.deref (.value [.ptr loc (.tagged id)]) intType, s) (p, s) :=
    head_thread (.pure (.deref ..))
  rw [moveToken] at w
  obtain ⟨write, next⟩ := protected_write_left (v := .int z) trivial w
  rw [← moveToken] at next
  have bind : ThreadStep fs (ctx.plug (.value [.poison]), written s loc (.int z))
      (rest, written s loc (.int z)) := head_thread (.pure (.letE .anon (.value [.poison]) rest))
  refine ⟨_, _, ?_, next, cont⟩
  exact ((Relation.ReflTransGen.single (cp.fill [.deref intType, .writeL val, .letRhs .anon rest])).tail
    (deref.fill [.writeL val, .letRhs .anon rest])).tail (write.fill ctx) |>.tail bind

theorem targetStore {fs ft : FunctionEnv} {post : LocalPost} {src : ThreadConfig} {t : State}
    {r : Res} {n c slotId id : Nat} {slotLoc loc : Location} {ss st : Scalar} {z : Int} {rest : Expr}
    (cont : LocalBody fs ft post (storeRes r c slotId slotLoc id loc ss (.int z)) n
      src (rest, written t loc (.int z))) :
    LocalBody fs ft post (storeRes r c slotId slotLoc id loc ss st) (n + 4)
      src (.letE .anon (store (slotPlace slotLoc slotId) z) rest, t) := by
  let val := Expr.value [.int z]
  let ptr := Scalar.ptr loc (.tagged id)
  let ctx : Context := [.letRhs .anon rest]
  apply rightSame (ctx := [.deref intType, .writeL val, .letRhs .anon rest])
    (out := .value [ptr]) rfl
  · intro _ w
    obtain ⟨ht, _, stk⟩ := slotFacts w
    exact copy_head rfl ht stk w.targetWf
  · intro _ w _ _ step
    obtain ⟨ht, _, stk⟩ := slotFacts w
    exact copy_exact rfl ht stk step
  · apply rightDeref (ctx := [.writeL val, .letRhs .anon rest])
    apply rightStep (ctx := ctx) rfl
    · intro _ w
      rw [moveToken] at w
      exact ⟨_, _, (protected_write_right (v := .int z) trivial w).1⟩
    · intro _ w out after step
      rw [moveToken] at w
      obtain ⟨_, next, exactStep⟩ := protected_write_right (v := .int z) trivial w
      obtain ⟨rfl, rfl⟩ := exactStep out after step
      rw [← moveToken] at next
      exact ⟨_, next, rightLet (ctx := []) (v := .value [.poison]) cont⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3
