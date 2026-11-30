module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (runtimePool)
open Concurrent (PoolSteps PoolSafe)

private theorem result_tail (argG r : Source.Result) : Tail argG r.toExpr := by
  cases r <;> trivial

theorem body_tail {allowed : Sparse.Place → Prop} {scalarRel : OpenCall.ScalarRel}
    {resultRel : OpenCall.ResultRel} {eT eS : Source.Expr} (argGT argGS : Source.Result)
    (body : Callee.Body allowed scalarRel resultRel eT eS) : Tail argGT eT ∧ Tail argGS eS := by
  induction body with
  | ret => exact ⟨result_tail _ _, result_tail _ _⟩
  | store _ _ _ ih => exact ⟨⟨rfl, ⟨trivial, trivial⟩, ih.1⟩, ⟨rfl, ⟨trivial, trivial⟩, ih.2⟩⟩
  | targetLet _ ih => exact ⟨⟨rfl, result_tail _ _, ih.1⟩, ih.2⟩
  | sourceLet _ ih => exact ⟨ih.1, ⟨rfl, result_tail _ _, ih.2⟩⟩

theorem afterF_tail (cell : Sparse.Place) (call : CallId) (arg : Source.Result) (side : Bool) :
    Tail arg (OpenCall.afterF cell call arg side) := by
  cases side with
  | false =>
    exact ⟨rfl, ⟨trivial, trivial⟩, rfl, ⟨rfl, rfl⟩,
      rfl, ⟨trivial, trivial⟩, rfl, trivial, rfl, trivial, trivial⟩
  | true =>
    exact ⟨rfl, ⟨trivial, trivial⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩

private theorem result_roundtrip (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

private theorem fill_tail {argG : Source.Result} {a b : Source.Expr} (k : List Source.Frame)
    (running : a.toResult = none) (input : Tail argG (Source.fill k a)) :
    Tail argG a ∧ (Tail argG b → Tail argG (Source.fill k b)) := by
  induction k generalizing a b with
  | nil => exact ⟨input, id⟩
  | cons frame rest ih =>
    have frameRunning : (frame.fill a).toResult = none := by cases frame <;> rfl
    obtain ⟨input, restore⟩ := ih (b := frame.fill b) frameRunning input
    change Tail argG a ∧ (Tail argG b → Tail argG (Source.fill rest (frame.fill b)))
    apply And.imp_right (fun within => restore ∘ within)
    cases frame <;> simp only [Source.Frame.fill, Tail] at input ⊢
    case callL => rw [input.1] at running; cases running
    case callR => rw [input.2, result_roundtrip] at running; cases running
    case writeL => exact ⟨input.1, fun h => ⟨h, input.2⟩⟩
    case writeR => exact ⟨input.2, fun h => ⟨input.1, h⟩⟩
    case letRhs => exact ⟨input.2.1, fun h => ⟨input.1, h, input.2.2⟩⟩
    all_goals exact ⟨input, id⟩

private theorem bind_tail {argG : Source.Result} {binder : Option String}
    {rhs rest : Source.Expr} {r : Source.Result} (input : Tail argG (.letE binder rhs rest)) :
    Tail argG (rest.bindResult binder r) := by
  obtain ⟨rfl, _, tail⟩ := input
  exact tail

private theorem copy_bind_tail {argG : Source.Result} {a b : Source.Expr} {s next : Sparse.State}
    (rule : Source.CopyBindHead a s b next []) (input : Tail argG a) : Tail argG b := by
  cases rule with
  | bind => exact bind_tail input
  | copyPositive | copyZero => trivial

private abbrev TailHead (program : OpenCall.Program) : Source.HeadRelation :=
  fun e s out s' spawned =>
    OpenCall.Head program e s out s' spawned ∨ SuffixHead e s out s' spawned ∨ LoadHead e s out s' spawned

private theorem head_tail {program other : OpenCall.Program} {argG : Source.Result}
    (agree : program "g" = other "g")
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {a b : Source.Expr} {s next : Sparse.State}
    (rule : Head program a s b next []) (input : Tail argG a) :
    TailHead other a s b next [] ∧ Tail argG b := by
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => exact input.elim
    | entry entry =>
      cases entry with
      | initCallIS | retagIS => exact input.elim
      | copyBind copy => exact ⟨Or.inr (Or.inr (.copyBind copy)), copy_bind_tail copy input⟩
      | openCall rule =>
        cases rule with
        | pure pureRule =>
          cases pureRule with
          | @callPS name arg fn lookup =>
            have nameEq : name = "g" := by
              simpa only [OpenCall.callExpr, Tail, Expr.val.injEq, List.cons.injEq,
                Sparse.Scalar.function.injEq, and_true] using input.1
            subst name
            have eq : arg = argG := by
              simpa only [result_roundtrip, Option.some.injEq] using congrArg Expr.toResult input.2
            subst arg
            exact ⟨Or.inl (.pure (.callPS (agree ▸ lookup))), body fn lookup⟩
          | letPS result => exact ⟨Or.inl (.pure (.letPS result)), bind_tail input⟩
        | write size heap tree access => exact ⟨Or.inl (.write size heap tree access), trivial⟩
  · refine ⟨Or.inr (Or.inl (Or.inl rule)), ?_⟩
    cases rule with
    | letPS => exact bind_tail input
    | headImpure exp _ => cases exp <;> trivial
  · refine ⟨Or.inr (Or.inl (Or.inr rule)), ?_⟩
    cases rule with
    | letPS => exact bind_tail input
    | headImpure exp _ => cases exp; trivial
  · refine ⟨Or.inr (Or.inr rule), ?_⟩
    cases rule with
    | copyBind copy => exact copy_bind_tail copy input
    | derefPS => trivial

theorem tail_step {program other : OpenCall.Program} {argG : Source.Result}
    (agree : program "g" = other "g")
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s next : Sparse.State} {thread : Thread}
    (input : Tail argG e) (step : Step program s e thread next) :
    Activation.Step other s e thread next ∧ ∀ e', thread = .inl e' → Tail argG e' := by
  obtain ⟨out, ⟨k, redex, reduct, rfl, rfl, rule⟩, rfl⟩ := step
  have running : redex.toResult = none :=
    Source.prim_step_result_stuck (bounds program) ⟨[], _, _, rfl, rfl, rule⟩
  obtain ⟨redexOk, restore⟩ := fill_tail (b := reduct) k running input
  obtain ⟨rule, after⟩ := head_tail agree body rule redexOk
  constructor
  · rcases rule with rule | rule | rule
    · exact Or.inl ⟨_, ⟨k, _, _, rfl, rfl, rule⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨_, ⟨k, _, _, rfl, rfl, rule⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, ⟨k, _, _, rfl, rfl, rule⟩, rfl⟩)
  · intro e' eq
    cases h : (Source.fill k reduct).toResult with
    | none =>
      have shape : Source.fill k reduct = e' := by simpa [asThread, h] using eq
      exact shape ▸ restore after
    | some result => simp [asThread, h] at eq

private def PoolTail (argG : Source.Result) (pool : Pool) : Prop :=
  ∀ {i : Nat} {e : Source.Expr}, pool.threads[i]? = some (.inl e) → Tail argG e

private theorem singleton_tail {argG : Source.Result} {e : Source.Expr} {s : Sparse.State}
    (input : Tail argG e) : PoolTail argG (runtimePool (.inl e, s)) := by
  intro i expr lookup
  cases i with
  | zero => cases lookup; exact input
  | succ i => simp [runtimePool] at lookup

private theorem transport {argG : Source.Result} {before after : OpenCall.LeafStep}
    (one : ∀ {s e next state}, Tail argG e → before s e next state →
      after s e next state ∧ ∀ e', next = .inl e' → Tail argG e')
    {first last : Pool} {schedule : List Nat} (input : PoolTail argG first)
    (run : PoolSteps before first schedule last) :
    PoolSteps after first schedule last ∧ PoolTail argG last := by
  induction run with
  | refl => exact ⟨.refl, input⟩
  | @cons pool _ _ index _ chosen _ ih =>
    cases chosen with
    | @run expr next state lookup step =>
      obtain ⟨matched, preserves⟩ := one (input lookup) step
      have after : PoolTail argG (pool.replace index next state) := by
        intro i expr atSlot
        simp only [Concurrent.Pool.replace] at atSlot
        by_cases same : i = index
        · subst i
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1] at atSlot
          exact preserves expr (Option.some.inj atSlot)
        · rw [List.getElem?_set_ne (Ne.symm same)] at atSlot
          exact input atSlot
      obtain ⟨suffix, out⟩ := ih after
      exact ⟨.cons (.run lookup matched) suffix, out⟩

private theorem install_agrees (program : OpenCall.Program) (p : Sparse.Place) :
    installReadF program p "g" = program "g" := by simp [installReadF]

theorem tail_runs_iff {program : OpenCall.Program} {p : Sparse.Place} {argG : Source.Result}
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s : Sparse.State} (input : Tail argG e)
    {last : Pool} {schedule : List Nat} :
    PoolSteps (Step (installReadF program p)) (runtimePool (.inl e, s)) schedule last ↔
      PoolSteps (Activation.Step program) (runtimePool (.inl e, s)) schedule last := by
  have agree := install_agrees program p
  have installedBody : ∀ fn, installReadF program p "g" = some fn → Tail argG (fn.apply argG) :=
    fun fn lookup => body fn (agree.symm ▸ lookup)
  exact ⟨fun run => (transport (tail_step agree installedBody) (singleton_tail input) run).1,
    fun run => (transport (fun ok step =>
      let ⟨matchStep, closure⟩ := tail_step agree.symm body ok (of_activation step)
      ⟨of_activation matchStep, closure⟩) (singleton_tail input) run).1⟩

theorem tail_safe_iff {program : OpenCall.Program} {p : Sparse.Place} {argG : Source.Result}
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s : Sparse.State} (input : Tail argG e) :
    PoolSafe (Step (installReadF program p)) (runtimePool (.inl e, s)) ↔
      PoolSafe (Activation.Step program) (runtimePool (.inl e, s)) := by
  have agree := install_agrees program p
  have installedBody : ∀ fn, installReadF program p "g" = some fn → Tail argG (fn.apply argG) :=
    fun fn lookup => body fn (agree.symm ▸ lookup)
  constructor <;> intro safe schedule last run i expr lookup
  · have installed := (tail_runs_iff (p := p) body input).mpr run
    have closed : PoolTail argG last := (transport (tail_step agree installedBody) (singleton_tail input) installed).2
    obtain ⟨next, state, step⟩ := safe installed lookup
    exact ⟨next, state, (tail_step agree installedBody (closed lookup) step).1⟩
  · obtain ⟨matched, closed⟩ := transport (tail_step agree installedBody) (singleton_tail input) run
    obtain ⟨next, state, step⟩ := safe matched lookup
    exact ⟨next, state, of_activation (tail_step agree.symm body (closed lookup) (of_activation step)).1⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
