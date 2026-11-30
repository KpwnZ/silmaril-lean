module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Syntax
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Resources

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA Iris.Algebra
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

theorem unfill {fns : FunctionEnv} {e e' : Expr} {s s' : State}
    (step : ThreadStep fns (e, s) (e', s')) :
    ∃ k redex event dst, e = Context.plug k redex ∧ e' = Context.plug k dst ∧
      HeadStep fns s redex event s' dst := by
  cases step with
  | step prim =>
    change PrimStep fns e s _ e' s' _ at prim
    cases prim with
    | context k h => exact ⟨k, _, _, _, rfl, rfl, h⟩

theorem head_thread {fns : FunctionEnv} {e e' : Expr} {s s' : State} {event : ExprEvent}
    (step : HeadStep fns s e event s' e') : ThreadStep fns (e, s) (e', s') :=
  .step (.context [] step)

private theorem absent_of_domain {s t : Heap} {loc : Location}
    (same : (s[loc]?).isSome ↔ (t[loc]?).isSome) (missing : s[loc]? = none) :
    t[loc]? = none := by
  cases found : t[loc]? with
  | none => rfl
  | some value =>
    have live := same.mpr (by simp [found])
    rw [missing] at live
    contradiction

private theorem scalar_eq_dom {s t : Heap} {l r : Scalar}
    (same : ∀ loc : Location, (s[loc]?).isSome ↔ (t[loc]?).isSome)
    (eval : ScalarEq s l r) : ScalarEq t l r := by
  cases eval with
  | int z => exact .int z
  | ptr l x y => exact .ptr l x y
  | unallocLeft h => exact .unallocLeft (absent_of_domain (same _) h)
  | unallocRight h => exact .unallocRight (absent_of_domain (same _) h)

private theorem evaluation_dom {s t : Heap} {op l r result}
    (same : ∀ loc : Location, (s[loc]?).isSome ↔ (t[loc]?).isSome)
    (eval : BinOpEval s op l r result) : BinOpEval t op l r result := by
  cases eval with
  | eqTrue eq => exact .eqTrue (scalar_eq_dom same eq)
  | eqFalse ne => exact .eqFalse ne
  | _ => constructor

theorem pure_silent {fs ft : FunctionEnv} {s t : Heap} {e e' : Expr}
    (same : ∀ loc : Location, (s[loc]?).isSome ↔ (t[loc]?).isSome)
    (step : PureExprStep fs s e .silent e') : PureExprStep ft t e .silent e' := by
  cases step with
  | binOp ev => exact .binOp (evaluation_dom same ev)
  | proj nonneg found => exact .proj nonneg found
  | conc => exact .conc _ _
  | ref => exact .ref _ _ _
  | deref => exact .deref _ _ _
  | letE => exact .letE _ _ _
  | case nonneg found => exact .case nonneg found

private theorem eval_public {r : Res} {heap : Heap} {op l m out}
    (step : BinOpEval heap op l m out) (left : Res.ScalarRel r l l) :
    Res.ScalarRel r out out := by
  cases step <;> first | rfl | exact ⟨rfl, rfl, left.2.2⟩

theorem pure_public {fns : FunctionEnv} {r : Res} {heap : Heap} {e e' : Expr}
    (step : PureExprStep fns heap e .silent e') (ok : PublicExpr r e) :
    PublicExpr r e' := by
  cases step with
  | binOp ev =>
    exact value_refl_iff.mpr fun x mem => by
      simp only [List.mem_singleton] at mem
      subst x
      exact eval_public ev (value_refl_iff.mp ok.1 _ (by simp))
  | proj _ found =>
    exact value_refl_iff.mpr fun x mem => by
      simp only [List.mem_singleton] at mem
      subst x
      exact value_refl_iff.mp ok.1 _ (List.mem_of_getElem? found)
  | conc =>
    exact value_refl_iff.mpr fun x mem =>
      (List.mem_append.mp mem).elim (value_refl_iff.mp ok.1 x) (value_refl_iff.mp ok.2 x)
  | ref =>
    exact value_refl_iff.mpr fun x mem => by
      simp only [List.mem_singleton] at mem
      subst x
      exact pointer_rel_iff.mpr ok
  | deref base tag ty =>
    exact pointer_rel_iff.mp (value_refl_iff.mp ok (.ptr base tag) (by simp))
  | letE => exact binder_public ok.1 ok.2
  | case _ found => exact list_public_iff.mp ok.2 _ (List.mem_of_getElem? found)

private theorem args_length {binders : List Binder} {vs : List Value} {e out : Expr}
    (sub : Expr.substArgs binders vs e = some out) : binders.length = vs.length := by
  induction binders generalizing vs e with
  | nil => cases vs <;> first | rfl | contradiction
  | cons b bs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact congrArg Nat.succ (ih sub)

private theorem args_exists {binders : List Binder} {vs : List Value} (e : Expr)
    (arity : binders.length = vs.length) : ∃ e', Expr.substArgs binders vs e = some e' := by
  induction binders generalizing vs e with
  | nil =>
    cases vs with
    | nil => exact ⟨e, rfl⟩
    | cons => contradiction
  | cons b bs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih _ (Nat.succ.inj arity)

theorem pure_progress {fs ft : FunctionEnv} {s t : Heap} {e e' : Expr} {event : PureEvent}
    (lookups : SimLocalFunsLookup fs ft)
    (same : ∀ loc : Location, (s[loc]?).isSome ↔ (t[loc]?).isSome)
    (step : PureExprStep fs s e event e') :
    ∃ next, PureExprStep ft t e event next := by
  cases event with
  | silent => exact ⟨e', pure_silent same step⟩
  | newCall name =>
    cases step with
    | call got sub =>
      obtain ⟨fn, lookup, arity⟩ := lookups name _ got
      obtain ⟨_, sub'⟩ := args_exists fn.body (arity.symm.trans (args_length sub))
      exact ⟨_, .call lookup sub'⟩

private theorem read_exists {s t : Heap} {base : Location} {n : Nat}
    (same : ∀ loc : Location, (s[loc]?).isSome ↔ (t[loc]?).isSome)
    {v : Value} (read : readMem s base n = some v) :
    ∃ v', readMem t base n = some v' := by
  obtain ⟨len, cells⟩ := readMem_eq_some_iff.mp read
  let contents := List.ofFn (n := n) fun i => (t[base.shift i.val]?).getD .poison
  refine ⟨contents, readMem_eq_some_iff.mpr ⟨by simp [contents], ?_⟩⟩
  intro i bound
  have live : (t[base.shift i]?).isSome := (same _).1 (by rw [cells i bound]; simpa [len])
  cases eq : t[base.shift i]? with
  | none => simp [eq] at live
  | some scalar => simp [contents, bound, eq]

theorem memory_progress {r : Res} {s t : State} {redex result : HeadExpr Expr}
    {event : HeadEvent} {s' : State} (world : Res.Wsat r s t)
    (step : MemoryHeadStep s redex event s' result) :
    ∃ event' t' result', MemoryHeadStep t redex event' t' result' := by
  obtain ⟨stacks, tags, calls, _, _⟩ := world.stateRel
  cases step with
  | @alloc base tag ty after step =>
    exact ⟨_, _, _, .alloc (.alloc ty _
      (initializeAllocation_cells t.memory ⟨t.memory.heap.freshBlock, 0⟩ ty.size t.nextTag))⟩
  | initCall body step => exact ⟨_, _, _, .initCall body .initCall⟩
  | @endCall c v after step =>
    cases step with
    | endCall _ _ rest top => exact ⟨_, _, _, .endCall (.endCall c v rest (calls ▸ top))⟩
  | copy read access bound =>
    obtain ⟨v, read'⟩ := read_exists (heap_domain world) read
    exact ⟨_, _, _, .copy read' (by rwa [← stacks, ← calls])
      (readMem_tagsIncluded world.targetWf read')⟩
  | write len defined access bound =>
    exact ⟨_, _, _, .write len (fun i hi => (heap_domain world _).1 (defined i hi))
      (by rwa [← stacks, ← calls]) (tags ▸ bound)⟩
  | free block access =>
    exact ⟨_, _, _, .free (fun loc same => (heap_domain world loc).symm.trans (block loc same))
      (by rwa [← stacks, ← calls])⟩
  | retag top step => exact ⟨_, _, _, .retag (calls ▸ top) (by rwa [← stacks, ← tags, ← calls])⟩

theorem body_progress {r : Res} {fs ft : FunctionEnv} {e : Expr} {s t : State}
    (lookups : SimLocalFunsLookup fs ft) (world : Res.Wsat r s t)
    (safe : NeverStuck fs (e, s)) : Terminal (e, t) ∨ Reducible ft (e, t) := by
  rcases safe _ .refl with ret | ⟨⟨e', s'⟩, step⟩
  · exact .inl ret
  obtain ⟨k, redex, event, _, rfl, _, h⟩ := unfill step
  right
  cases h with
  | pure step =>
    obtain ⟨_, target⟩ := pure_progress lookups (heap_domain world) step
    exact ⟨_, (head_thread (.pure target)).fill k⟩
  | memory step =>
    obtain ⟨_, _, _, target⟩ := memory_progress world step
    exact ⟨_, (head_thread (.memory target)).fill k⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
