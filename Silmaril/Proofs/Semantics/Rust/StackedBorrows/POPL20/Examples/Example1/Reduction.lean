module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms

/-!
Focused reductions and composition rules for the Example 1 simulation. Each
target-only reduction decreases the index, and the over-call rule keeps the
caller resource while passing an empty argument resource.
-/


public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

inductive Ready : Expr → Prop where
  | init (body : Expr) : Ready (.initCall body)
  | alloc (ty : PointeeType) : Ready (.alloc ty)
  | copy (base : Location) (tag : Tag) (ty : PointeeType) : Ready (.copy (.place base tag ty))
  | write (base : Location) (tag : Tag) (ty : PointeeType) (v : Value) :
      Ready (.write (.place base tag ty) (.value v))
  | free (base : Location) (tag : Tag) (ty : PointeeType) : Ready (.free (.place base tag ty))
  | retag (v : Value) (pk : PointerKind) (ty : PointeeType) (kind : RetagKind) :
      Ready (.retag (.value v) pk ty kind)
  | deref (base : Location) (tag : Tag) (ty : PointeeType) :
      Ready (.deref (.value [.ptr base tag]) ty)
  | letE (binder : Binder) (v : Result) (body : Expr) : Ready (.letE binder v.toExpr body)
  | call (name : String) : Ready (.call (.value [.fnPtr name]) [])

theorem Ready.nonresult {e : Expr} (ready : Ready e) : e.toResult = none := by
  cases ready <;> rfl

private theorem Ready.hole_result {e hole : Expr} {item : ContextItem}
    (ready : Ready e) (eq : item.plug hole = e) : ∃ out, hole.toResult = some out := by
  cases ready <;> cases item <;> try contradiction
  all_goals try cases ‹Result›
  all_goals first
    | cases eq; exact ⟨_, rfl⟩
    | simp [ContextItem.plug, Result.toExpr] at eq

private theorem context_result {e hole : Expr} {ctx : Context}
    (ready : Ready e) (eq : ctx.plug hole = e) :
    ctx = [] ∨ ∃ out, hole.toResult = some out := by
  induction ctx generalizing hole with
  | nil => exact .inl rfl
  | cons item rest ih =>
    right
    rcases ih (hole := item.plug hole) eq with rfl | ⟨out, found⟩
    · exact ready.hole_result eq
    · exact ((Context.plug_toResult_eq_some_iff [item] hole).mp found).2 |> fun h => ⟨out, h⟩

theorem ready_head {fns : FunctionEnv} {e out : Expr} {s s' : State} (ready : Ready e)
    (step : ThreadStep fns (e, s) (out, s')) : ∃ event, HeadStep fns s e event s' out := by
  obtain ⟨ctx, hole, event, result, eq, rfl, head⟩ := unfill step
  rcases context_result ready eq.symm with rfl | ⟨ret, found⟩
  · subst e
    exact ⟨event, head⟩
  · have h := (head_thread head).toResult_eq_none
    rw [found] at h
    contradiction

theorem init_inv {fs : FunctionEnv} {e out : Expr} {s s' : State}
    (step : ThreadStep fs (.initCall e, s) (out, s')) :
    out = e ∧ s' = s.initCall.2 := by
  obtain ⟨_, head⟩ := ready_head (.init e) step
  generalize eq : Expr.initCall e = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | initCall body h => cases eq; cases h; exact ⟨rfl, rfl⟩
    | _ => contradiction

theorem alloc_inv {fs : FunctionEnv} {ty : PointeeType} {out : Expr} {s s' : State}
    (step : ThreadStep fs (.alloc ty, s) (out, s')) :
    ∃ mem, out = .place ⟨s.memory.heap.freshBlock, 0⟩ (.tagged s.nextTag) ty ∧
      s' = ⟨mem, s.calls, s.nextTag + 1, s.nextCall⟩ ∧
      AllocationCells s.memory mem ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag := by
  obtain ⟨_, head⟩ := ready_head (.alloc ty) step
  generalize eq : Expr.alloc ty = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | alloc h => cases eq; cases h; exact ⟨_, rfl, rfl, by assumption⟩
    | _ => contradiction

theorem copy_inv {fs : FunctionEnv} {loc : Location} {tag : Tag} {ty : PointeeType}
    {out : Expr} {s s' : State}
    (step : ThreadStep fs (.copy (.place loc tag ty), s) (out, s')) :
    ∃ v stacks, out = .value v ∧ s' = {s with memory := {s.memory with stacks}} ∧
      readMem s.memory.heap loc ty.size = some v ∧
      memoryAccess s.memory.stacks loc ty.size .read tag s.calls = some stacks := by
  obtain ⟨_, head⟩ := ready_head (.copy loc tag ty) step
  generalize eq : Expr.copy (.place loc tag ty) = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | copy read access _ => cases eq; exact ⟨_, _, rfl, rfl, read, access⟩
    | _ => contradiction

theorem write_inv {fs : FunctionEnv} {loc : Location} {tag : Tag} {ty : PointeeType} {v : Value}
    {out : Expr} {s s' : State}
    (step : ThreadStep fs (.write (.place loc tag ty) (.value v), s) (out, s')) :
    ∃ stacks, out = .value [.poison] ∧ s' = {s with memory := ⟨writeMem s.memory.heap loc v, stacks⟩} ∧
      memoryAccess s.memory.stacks loc ty.size .write tag s.calls = some stacks ∧
      v.length = ty.size := by
  obtain ⟨_, head⟩ := ready_head (.write loc tag ty v) step
  generalize eq : Expr.write (.place loc tag ty) (.value v) = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | write length _ access _ => cases eq; exact ⟨_, rfl, rfl, access, length⟩
    | _ => contradiction

theorem free_inv {fs : FunctionEnv} {loc : Location} {tag : Tag} {ty : PointeeType}
    {out : Expr} {s s' : State}
    (step : ThreadStep fs (.free (.place loc tag ty), s) (out, s')) :
    ∃ stacks, out = .value [.poison] ∧ s' = {s with memory := ⟨freeMem s.memory.heap loc ty.size, stacks⟩} ∧
      memoryDeallocated s.memory.stacks loc ty.size tag s.calls = some stacks ∧
      (∀ l : Location, l.block = loc.block → ((s.memory.heap[l]?).isSome ↔ l ∈ loc.range ty.size)) := by
  obtain ⟨_, head⟩ := ready_head (.free loc tag ty) step
  generalize eq : Expr.free (.place loc tag ty) = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | free block access => cases eq; exact ⟨_, rfl, rfl, access, block⟩
    | _ => contradiction

theorem retag_inv {fs : FunctionEnv} {v : Value} {out : Expr} {s s' : State}
    (step : ThreadStep fs (.retag (.value v) (.ref true) (.fixedSize 1) .default, s) (out, s')) :
    ∃ loc parent tag stacks counter call rest,
      v = [.ptr loc parent] ∧
      out = .value [.ptr loc tag] ∧ s' = {s with memory := {s.memory with stacks}, nextTag := counter} ∧
      s.calls = call :: rest ∧
      retagTyped s.memory.stacks s.nextTag s.calls call loc parent .default (.ref true) (.fixedSize 1) =
        some (tag, stacks, counter) := by
  obtain ⟨_, head⟩ := ready_head (.retag v _ _ _) step
  generalize eq : Expr.retag (.value v) (.ref true) (.fixedSize 1) .default = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | retag top retag => cases eq; exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, top, retag⟩
    | _ => contradiction

theorem deref_inv {fs : FunctionEnv} {loc : Location} {tag : Tag} {ty : PointeeType}
    {out : Expr} {s s' : State}
    (step : ThreadStep fs (.deref (.value [.ptr loc tag]) ty, s) (out, s')) :
    out = .place loc tag ty ∧ s' = s := by
  obtain ⟨_, head⟩ := ready_head (.deref loc tag ty) step
  generalize eq : Expr.deref (.value [.ptr loc tag]) ty = redex at head
  cases head with
  | pure h =>
    cases h with
    | deref => cases eq; exact ⟨rfl, rfl⟩
    | _ => contradiction
  | memory h => cases h <;> contradiction

private theorem result_injective {a b : Result} (eq : a.toExpr = b.toExpr) : a = b := by
  cases a <;> cases b <;> cases eq <;> rfl

theorem let_inv {fs : FunctionEnv} {binder : Binder} {rhs : Result} {body out : Expr} {s s' : State}
    (step : ThreadStep fs (.letE binder rhs.toExpr body, s) (out, s')) :
    out = binder.subst rhs body ∧ s' = s := by
  obtain ⟨_, head⟩ := ready_head (.letE binder rhs body) step
  generalize eq : Expr.letE binder rhs.toExpr body = redex at head
  cases head with
  | pure h =>
    cases h with
    | @letE binder' rhs' body' =>
      injection eq with hb hv he
      subst binder' body'
      have same := result_injective hv
      subst rhs'
      exact ⟨rfl, rfl⟩
    | _ => contradiction
  | memory h => cases h <;> contradiction

theorem focus_safe {fs : FunctionEnv} {ctx : Context} {e : Expr} {s : State}
    (nonresult : e.toResult = none) (safe : NeverStuck fs (ctx.plug e, s)) :
    ∃ out s', ThreadStep fs (e, s) (out, s') := by
  rcases safe _ .refl with ⟨ret, found⟩ | ⟨⟨out, after⟩, step⟩
  · rw [((Context.plug_toResult_eq_some_iff ctx e).mp found).2] at nonresult
    contradiction
  · obtain ⟨hole, _, h⟩ := ThreadStep.fill_tstep_inv nonresult step
    exact ⟨hole, after, h⟩

/-- Simulate one paired reduction, with the source focus justified by
never-stuckness and the target focus matched for every target successor. -/
theorem paired {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context} {es et : Expr}
    {s t : State} {r : Res} {n : Nat}
    (notS : es.toResult = none) (notT : et.toResult = none)
    (progress : ∀ frame, Res.Wsat (frame • r) s t → (∃ x a, ThreadStep fs (es, s) (x, a)) →
      ∃ y b, ThreadStep ft (et, t) (y, b))
    (advance : ∀ frame, Res.Wsat (frame • r) s t → (∃ x a, ThreadStep fs (es, s) (x, a)) →
      ∀ y b, ThreadStep ft (et, t) (y, b) →
      ∃ x a r', ThreadStep fs (es, s) (x, a) ∧ Res.Wsat (frame • r') a b ∧
        LocalBody fs ft post r' n (ctxS.plug x, a) (ctxT.plug y, b)) :
    LocalBody fs ft post r n (ctxS.plug es, s) (ctxT.plug et, t) := by
  apply LocalBody.intro
  intro safe frame world
  have available := focus_safe notS safe
  obtain ⟨y, b, step⟩ := progress frame world available
  refine ⟨.inr ⟨_, step.fill ctxT⟩, ?_, .inl ?_⟩
  · intro ret found
    rw [((Context.plug_toResult_eq_some_iff ctxT et).mp found).2] at notT
    contradiction
  · rintro ⟨out, after⟩ step
    obtain ⟨hole, rfl, focus⟩ := ThreadStep.fill_tstep_inv notT step
    obtain ⟨x, a, r', step, w, next⟩ := advance frame world available hole after focus
    exact ⟨_, r', n, .inl (.single (step.fill ctxS)), w, next⟩

theorem pairedExact {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context} {es et : Expr}
    {s t : State} {r : Res} {n : Nat}
    (notS : es.toResult = none) (notT : et.toResult = none)
    (prepare : ∀ frame, Res.Wsat (frame • r) s t → (∃ x a, ThreadStep fs (es, s) (x, a)) →
      ∃ x a y b r', ThreadStep fs (es, s) (x, a) ∧ ThreadStep ft (et, t) (y, b) ∧
        (∀ out after, ThreadStep ft (et, t) (out, after) → out = y ∧ after = b) ∧
        Res.Wsat (frame • r') a b ∧ LocalBody fs ft post r' n (ctxS.plug x, a) (ctxT.plug y, b)) :
    LocalBody fs ft post r n (ctxS.plug es, s) (ctxT.plug et, t) := by
  apply paired notS notT
  · intro frame w available
    obtain ⟨_, _, y, b, _, _, step, _⟩ := prepare frame w available
    exact ⟨y, b, step⟩
  · intro frame w available out after taken
    obtain ⟨x, a, y, b, r', src, _, exactStep, world, cont⟩ := prepare frame w available
    obtain ⟨rfl, rfl⟩ := exactStep out after taken
    exact ⟨x, a, r', src, world, cont⟩

theorem pairedLet {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n : Nat} {bs bt : Binder} {xs xt : Result} {es et : Expr}
    (cont : LocalBody fs ft post r n
      (ctxS.plug (bs.subst xs es), s) (ctxT.plug (bt.subst xt et), t)) :
    LocalBody fs ft post r n (ctxS.plug (.letE bs xs.toExpr es), s)
      (ctxT.plug (.letE bt xt.toExpr et), t) := by
  apply pairedExact rfl rfl
  intro _ world _
  exact ⟨_, _, _, _, r, head_thread (.pure (.letE ..)), head_thread (.pure (.letE ..)),
    fun _ _ step => let_inv step, world, cont⟩

theorem pairedDeref {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n : Nat} {loc : Location} {tag : Tag} {ty : PointeeType}
    (cont : LocalBody fs ft post r n
      (ctxS.plug (.place loc tag ty), s) (ctxT.plug (.place loc tag ty), t)) :
    LocalBody fs ft post r n (ctxS.plug (.deref (.value [.ptr loc tag]) ty), s)
      (ctxT.plug (.deref (.value [.ptr loc tag]) ty), t) := by
  apply pairedExact rfl rfl
  intro _ world _
  exact ⟨_, _, _, _, r, head_thread (.pure (.deref ..)), head_thread (.pure (.deref ..)),
    fun _ _ step => deref_inv step, world, cont⟩

theorem rightStep {fs ft : FunctionEnv} {post : LocalPost} {ctx : Context} {et : Expr}
    {s : ThreadConfig} {t : State} {r : Res} {n : Nat} (notT : et.toResult = none)
    (progress : ∀ frame, Res.Wsat (frame • r) s.2 t → ∃ y b, ThreadStep ft (et, t) (y, b))
    (advance : ∀ frame, Res.Wsat (frame • r) s.2 t → ∀ y b, ThreadStep ft (et, t) (y, b) →
      ∃ r', Res.Wsat (frame • r') s.2 b ∧ LocalBody fs ft post r' n s (ctx.plug y, b)) :
    LocalBody fs ft post r (n + 1) s (ctx.plug et, t) := by
  apply LocalBody.intro
  intro _ frame world
  obtain ⟨y, b, step⟩ := progress frame world
  refine ⟨.inr ⟨_, step.fill ctx⟩, ?_, .inl ?_⟩
  · intro ret found
    rw [((Context.plug_toResult_eq_some_iff ctx et).mp found).2] at notT
    contradiction
  · rintro ⟨out, after⟩ step
    obtain ⟨hole, rfl, focus⟩ := ThreadStep.fill_tstep_inv notT step
    obtain ⟨r', w, next⟩ := advance frame world hole after focus
    exact ⟨s, r', n, .inr ⟨Nat.lt_succ_self n, rfl⟩, w, next⟩

theorem rightSame {fs ft : FunctionEnv} {post : LocalPost} {ctx : Context} {et out : Expr}
    {s : ThreadConfig} {t : State} {r : Res} {n : Nat} (notT : et.toResult = none)
    (step : ∀ frame, Res.Wsat (frame • r) s.2 t → ThreadStep ft (et, t) (out, t))
    (inv : ∀ frame, Res.Wsat (frame • r) s.2 t → ∀ y b, ThreadStep ft (et, t) (y, b) →
      y = out ∧ b = t)
    (cont : LocalBody fs ft post r n s (ctx.plug out, t)) :
    LocalBody fs ft post r (n + 1) s (ctx.plug et, t) := by
  apply rightStep notT
  · intro frame w
    exact ⟨out, t, step frame w⟩
  · intro frame w y b edge
    obtain ⟨rfl, rfl⟩ := inv frame w y b edge
    exact ⟨r, w, cont⟩

theorem rightLet {fs ft : FunctionEnv} {post : LocalPost} {ctx : Context}
    {s : ThreadConfig} {t : State} {r : Res} {n : Nat} {b : Binder} {v : Result} {e : Expr}
    (cont : LocalBody fs ft post r n s (ctx.plug (b.subst v e), t)) :
    LocalBody fs ft post r (n + 1) s (ctx.plug (.letE b v.toExpr e), t) :=
  rightSame rfl (fun _ _ => head_thread (.pure (.letE ..))) (fun _ _ _ _ h => let_inv h) cont

theorem rightDeref {fs ft : FunctionEnv} {post : LocalPost} {ctx : Context}
    {s : ThreadConfig} {t : State} {r : Res} {n : Nat} {loc : Location} {tag : Tag}
    {ty : PointeeType}
    (cont : LocalBody fs ft post r n s (ctx.plug (.place loc tag ty), t)) :
    LocalBody fs ft post r (n + 1) s (ctx.plug (.deref (.value [.ptr loc tag]) ty), t) :=
  rightSame rfl (fun _ _ => head_thread (.pure (.deref ..))) (fun _ _ _ _ h => deref_inv h) cont

theorem leftSteps {fs ft : FunctionEnv} {post : LocalPost} {src tgt : ThreadConfig}
    {r : Res} {n : Nat}
    (advance : NeverStuck fs src → ∀ frame, Res.Wsat (frame • r) src.2 tgt.2 →
      ∃ src', ThreadStep.RTC fs src src' ∧ src'.2 = src.2 ∧ LocalBody fs ft post r n src' tgt) :
    LocalBody fs ft post r n src tgt := by
  apply LocalBody.intro
  intro safe frame world
  obtain ⟨src', path, stateEq, next⟩ := advance safe frame world
  cases next with
  | intro clauses =>
    have w : Res.Wsat (frame • r) src'.2 tgt.2 := stateEq ▸ world
    obtain ⟨avail, ret, branch⟩ := clauses (fun stop rest => safe stop (path.trans rest)) frame w
    refine ⟨avail, ?_, ?_⟩
    · intro rt returned
      obtain ⟨rs, state, r', finish, w, post⟩ := ret rt returned
      exact ⟨rs, state, r', path.trans finish, w, post⟩
    · rcases branch with ordinary | call
      · left
        intro tgt' step
        obtain ⟨src'', r', n', progress, nextWorld, body⟩ := ordinary tgt' step
        rcases progress with moves | ⟨lt, rfl⟩
        · exact ⟨src'', r', n', .inl (moves.trans_right path), nextWorld, body⟩
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with rfl | moves
          · exact ⟨_, r', n', .inr ⟨lt, rfl⟩, nextWorld, body⟩
          · exact ⟨_, r', n', .inl moves, nextWorld, body⟩
      · right
        obtain ⟨ks, kt, name, argsS, argsT, state, rc, ra, eq, pre, w, args, resume⟩ := call
        exact ⟨ks, kt, name, argsS, argsT, state, rc, ra, eq, path.trans pre, w, args, resume⟩

private theorem nullary_progress {fs ft : FunctionEnv} {name : String} {s t : State}
    (lookups : SimLocalFunsLookup fs ft) (red : ∃ x a, ThreadStep fs (.call (.value [.fnPtr name]) [], s) (x, a)) :
    Reducible ft (.call (.value [.fnPtr name]) [], t) := by
  obtain ⟨x, a, step⟩ := red
  obtain ⟨evt, head⟩ := ready_head (.call name) step
  generalize eq : Expr.call (.value [.fnPtr name]) [] = e at head
  cases head with
  | pure h =>
    cases h with
    | @call name' fn values body lookup sub =>
      injection eq with callee args
      have names : name = name' := by simpa using callee
      subst name'
      have noValues : values = [] := by simpa using args.symm
      subst values
      obtain ⟨target, found, arity⟩ := lookups name _ lookup
      have noArgs : target.binders = [] := by
        cases hS : fn.binders with
        | nil => exact List.length_eq_zero_iff.mp (arity.symm.trans (congrArg List.length hS))
        | cons => simp [Expr.substArgs, hS] at sub
      exact ⟨_, head_thread (.pure (.call (values := []) (body := target.body) found (by simp [noArgs, Expr.substArgs])))⟩
    | _ => contradiction
  | memory h => cases h <;> contradiction

theorem overCall {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context} {name : String}
    {s t : State} {r : Res} {n : Nat}
    (lookups : SimLocalFunsLookup fs ft)
    (resume : ∀ r' v s' t', Res.ValueRel r' v v → t.calls = t'.calls →
      LocalBody fs ft post (r • r') n (ctxS.plug (.value v), s') (ctxT.plug (.value v), t')) :
    LocalBody fs ft post r n
      (ctxS.plug (.call (.value [.fnPtr name]) []), s)
      (ctxT.plug (.call (.value [.fnPtr name]) []), t) := by
  apply LocalBody.intro
  intro safe frame world
  obtain ⟨next, step⟩ := nullary_progress (t := t) lookups (focus_safe rfl safe)
  refine ⟨.inr ⟨_, step.fill ctxT⟩, ?_, .inr
    ⟨ctxS, ctxT, name, [], [], s, r, unit, rfl, .refl, ?_, .nil, ?_⟩⟩
  · intro result ret
    have h := ((Context.plug_toResult_eq_some_iff ctxT _).mp ret).2
    contradiction
  · rwa [unit_right_id_L]
  · intro r' vs vt s' t' values _ stack
    cases value_eq values
    exact ⟨n, resume r' vs s' t' values stack⟩

theorem finish {fs ft : FunctionEnv} {calls : ActiveCalls} {c : Nat} {r : Res} {n : Nat}
    {s t : State} {z : Int} (stack : t.calls = c :: calls) (token : ✓ r → Res.EndCallSat r c) :
    LocalBody fs ft (FunctionPost calls) r n (.value [.int z], s) (.value [.int z], t) := by
  apply LocalBody.intro
  intro _ _ world
  refine ⟨.inl ⟨_, rfl⟩, ?_, .inl ?_⟩
  · intro rt ret
    have h : some (Result.value [.int z]) = some rt := ret
    cases h
    exact ⟨.value [.int z], s, r, .refl, world, ⟨c, stack, token (valid_local world.valid)⟩, List.Forall₂.cons rfl .nil⟩
  · intro out step
    have impossible := step.toResult_eq_none
    contradiction

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
