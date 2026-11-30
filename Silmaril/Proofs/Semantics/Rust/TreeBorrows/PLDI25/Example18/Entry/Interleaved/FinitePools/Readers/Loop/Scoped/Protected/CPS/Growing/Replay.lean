module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (Prefix)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (AtG Tail)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (ReplayNoFork)
open PhaseScheduler (Model Slot runtimePool)
open OpenCall (callExpr seq)

/-- Only the literal outer calls and the current plan's named helpers
can dispatch. The helper argument may still contain the scope binder. -/
private def Code (m : Model) (plan : List ScopeSite) (calls : Bool) : Source.Expr → Prop
  | .val _ | .place _ | .var _ | .initCall | .alloc _ => True
  | .copy e | .deref e _ | .free e | .endCall e => Code m plan calls e
  | .write a b | .retag a b _ _ _ _ | .letE _ a b => Code m plan calls a ∧ Code m plan calls b
  | .call fn arg => calls = true ∧
      ((fn = .val [.function "f"] ∧ arg = m.argFS.toExpr) ∨
       (fn = .val [.function "g"] ∧ arg = m.argGS.toExpr) ∨
       ((∃ node ∈ plan, fn = .val [.function node.helper]) ∧ Code m plan calls arg))
  | _ => False

private theorem closed_code {m : Model} {plan : List ScopeSite} {calls : Bool} (r : Source.Result) :
    Code m plan calls r.toExpr := by
  cases r <;> trivial

private theorem result_subst (r value : Source.Result) (name : String) :
    r.toExpr.subst name value = r.toExpr := by
  cases r <;> simp only [Result.toExpr, Expr.subst]

private theorem result_ready (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

/-- Substituting a result for a variable preserves and reflects call-free syntax. -/
private theorem call_free_subst {m : Model} {plan : List ScopeSite} (e : Source.Expr) (name : String) (value : Source.Result) :
    Code m plan false (e.subst name value) ↔ Code m plan false e := by
  cases e <;> simp only [Expr.subst, Code, Bool.false_eq_true, false_and]
  case var x =>
    split <;> first | exact iff_of_true (closed_code value) trivial | rfl
  case endCall e | deref e _ | copy e | free e => exact call_free_subst e name value
  case write a b | retag a b _ _ _ _ =>
    exact and_congr (call_free_subst a name value) (call_free_subst b name value)
  case letE binder rhs body =>
    split
    · exact and_congr (call_free_subst rhs name value) Iff.rfl
    · exact and_congr (call_free_subst rhs name value) (call_free_subst body name value)
  all_goals rfl
termination_by structural e

private theorem enable_calls {m : Model} {plan : List ScopeSite} (e : Source.Expr)
    (h : Code m plan false e) : Code m plan true e := by
  cases e <;> simp only [Code, Bool.false_eq_true, false_and] at h ⊢
  case endCall e | deref e _ | copy e | free e => exact enable_calls e h
  case write a b | retag a b _ _ _ _ | letE _ a b =>
    exact ⟨enable_calls a h.1, enable_calls b h.2⟩
  all_goals first | exact h.elim | trivial
termination_by structural e

private theorem code_subst {m : Model} {plan : List ScopeSite} (e : Source.Expr) (h : Code m plan true e)
    (name : String) (value : Source.Result) : Code m plan true (e.subst name value) := by
  cases e <;> simp only [Expr.subst, Code, true_and] at h ⊢
  case var x => split <;> first | exact closed_code value | trivial
  case call fn arg =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨node, member, rfl⟩, code⟩
    · exact .inl ⟨by simp only [Expr.subst], result_subst ..⟩
    · exact .inr (.inl ⟨by simp only [Expr.subst], result_subst ..⟩)
    · exact .inr (.inr ⟨⟨node, member, by simp only [Expr.subst]⟩, code_subst arg code name value⟩)
  case endCall e | deref e _ | copy e | free e => exact code_subst e h name value
  case write a b | retag a b _ _ _ _ =>
    exact ⟨code_subst a h.1 name value, code_subst b h.2 name value⟩
  case letE binder rhs body =>
    split
    · exact ⟨code_subst rhs h.1 name value, h.2⟩
    · exact ⟨code_subst rhs h.1 name value, code_subst body h.2 name value⟩
  all_goals exact h
termination_by structural e

private theorem code_bind {m : Model} {plan : List ScopeSite} {binder : Option String} {body : Source.Expr}
    (h : Code m plan true body) (value : Source.Result) :
    Code m plan true (body.bindResult binder value) := by
  cases binder with
  | none => exact h
  | some name => exact code_subst body h name value

private theorem frame_code {m : Model} {plan : List ScopeSite} (frame : Source.Frame) {a b : Source.Expr}
    (running : a.toResult = none) (h : Code m plan true (frame.fill a)) :
    Code m plan true a ∧ (Code m plan true b → Code m plan true (frame.fill b)) := by
  cases frame <;> simp only [Source.Frame.fill, Code, true_and] at h ⊢
  case callL =>
    rcases h with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨⟨_, _, eq⟩, _⟩ <;> rw [eq] at running <;> cases running
  case callR =>
    rcases h with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨eq, ha⟩
    · rw [eq, result_ready] at running; cases running
    · rw [eq, result_ready] at running; cases running
    · exact ⟨ha, fun hb => .inr (.inr ⟨eq, hb⟩)⟩
  all_goals first
    | exact h.elim
    | exact ⟨h.1, fun hb => ⟨hb, h.2⟩⟩
    | exact ⟨h.2, fun hb => ⟨h.1, hb⟩⟩
    | exact ⟨h, id⟩

private theorem fill_code {m : Model} {plan : List ScopeSite} (frames : List Source.Frame) {a b : Source.Expr}
    (running : a.toResult = none) (h : Code m plan true (Source.fill frames a)) :
    Code m plan true a ∧ (Code m plan true b → Code m plan true (Source.fill frames b)) := by
  induction frames generalizing a b with
  | nil => exact ⟨h, id⟩
  | cons frame frames ih =>
    have under : (frame.fill a).toResult = none := by cases frame <;> rfl
    obtain ⟨inside, outer⟩ := ih (b := frame.fill b) under h
    obtain ⟨code, restore⟩ := frame_code frame running inside
    exact ⟨code, fun next => outer (restore next)⟩

private theorem flat_code {m : Model} {plan : List ScopeSite} {reads writes : Sparse.Place → Prop}
    {rel : OpenCall.ScalarRel} {t s : Source.Expr}
    (body : Callee.Read.BodyAt reads writes rel false t s) : Code m plan true s := by
  generalize depthEq : false = depth at body
  induction body with
  | ret | last | bind => trivial
  | read _ _ ih | discard _ _ ih | stored _ ih => exact ⟨trivial, ih depthEq⟩
  | store _ _ _ ih => exact ⟨⟨trivial, trivial⟩, ih depthEq⟩
  | invoke | child => cases depthEq

private theorem helper_call_code {m : Model} {plan : List ScopeSite} {node : ScopeSite}
    {id : Source.Expr} (member : node ∈ plan) (argument : Code m plan true id) :
    Code m plan true (.call (.val [.function node.helper]) id) :=
  ⟨rfl, .inr (.inr ⟨⟨node, member, rfl⟩, argument⟩)⟩

private theorem with_id_code {m : Model} {plan : List ScopeSite} {node : ScopeSite}
    {id inside : Source.Expr} (member : node ∈ plan) (arg : Code m plan true id)
    (code : Code m plan true inside) : Code m plan true (withId node inside id) :=
  ⟨helper_call_code member arg, code, arg, trivial⟩

private theorem body_code {m : Model} {plan todo : List ScopeSite}
    (admitted : ∀ node ∈ todo, node ∈ plan) : Code m plan true (body todo) := by
  induction todo with
  | nil => trivial
  | cons node todo ih =>
    exact ⟨trivial, with_id_code (admitted node (by simp)) trivial
      (ih (fun site member => admitted site (List.mem_cons_of_mem node member)))⟩

private theorem dispatch_code {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    (programs : Programs m plan reads) {name : String} {fn : OpenCall.Function}
    {arg : Source.Result} (lookup : m.sourceProgram name = some fn)
    (code : Code m plan true (callExpr name arg)) : Code m plan true (fn.apply arg) := by
  rcases code.2 with ⟨nameEq, argEq⟩ | ⟨nameEq, argEq⟩ | ⟨⟨node, member, nameEq⟩, _⟩
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    have args := congrArg Expr.toResult argEq
    rw [result_ready, result_ready] at args
    subst name
    cases Option.some.inj args
    obtain ⟨_, _, _, installed, _, applied⟩ := programs.f
    rw [installed] at lookup
    cases lookup
    rw [applied]
    exact body_code (fun _ h => h)
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    have args := congrArg Expr.toResult argEq
    rw [result_ready, result_ready] at args
    subst name
    cases Option.some.inj args
    rcases programs.g with certified | ⟨_, _, _, installed, _, applied⟩
    · obtain ⟨_, _, bodies⟩ := certified.related fn lookup
      exact flat_code (bodies m.argGT m.argGS)
    · rw [installed] at lookup
      cases lookup
      rw [applied]
      trivial
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    subst name
    obtain ⟨_, helper, _, installed, applied⟩ := programs.helpers node member
    rw [installed] at lookup
    have same : fn = helper := Option.some.inj lookup.symm
    subst fn
    have sample : Code m plan false (helper.apply (.val [.callId 0])) := by
      rw [(applied 0).2]
      trivial
    have template := (call_free_subst (m := m) (plan := plan) helper.body helper.parameter (.val [.callId 0])).mp sample
    exact enable_calls _ ((call_free_subst helper.body helper.parameter arg).mpr template)

private theorem copy_info {m : Model} {plan : List ScopeSite} {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (rule : Source.CopyBindHead a s b s' spawned) :
    a.toResult = none ∧ spawned = [] ∧ (Code m plan true a → Code m plan true b) := by
  cases rule with
  | bind => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
  | copyPositive | copyZero => exact ⟨rfl, rfl, fun _ => trivial⟩

private theorem scheduled_head_info {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    (programs : Programs m plan reads) {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (rule : Scheduled.Head m.sourceProgram a s b s' spawned) :
    a.toResult = none ∧ spawned = [] ∧ (Code m plan true a → Code m plan true b) := by
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => exact ⟨rfl, rfl, fun _ => trivial⟩
    | entry rule =>
      cases rule with
      | initCallIS | retagIS => exact ⟨rfl, rfl, fun _ => trivial⟩
      | copyBind rule => exact copy_info rule
      | openCall rule =>
        cases rule with
        | pure step =>
          cases step with
          | callPS found => exact ⟨rfl, rfl, dispatch_code programs found⟩
          | letPS => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
        | write => exact ⟨rfl, rfl, fun _ => trivial⟩
  · cases rule with
    | letPS => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
    | headImpure rule _ => cases rule <;> exact ⟨rfl, rfl, fun _ => trivial⟩
  · cases rule with
    | letPS => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
    | headImpure rule _ => cases rule; exact ⟨rfl, rfl, fun _ => trivial⟩
  · cases rule with
    | copyBind rule => exact copy_info rule
    | derefPS => exact ⟨rfl, rfl, fun _ => trivial⟩

private theorem code_of_thread {m : Model} {plan : List ScopeSite} {a b : Source.Expr} (h : Code m plan true a)
    (found : asThread a = .inl b) : Code m plan true b := by
  cases result : a.toResult with
  | none =>
    simp only [asThread, result, Sum.inl.injEq] at found
    exact found ▸ h
  | some r => simp [asThread, result] at found

private theorem primitive_code {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    (programs : Programs m plan reads) {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (code : Code m plan true a)
    (actual : Source.PrimStep (Fork.Head m.sourceProgram) a s b s' spawned) :
    spawned = [] ∧ Code m plan true b := by
  obtain ⟨frames, redex, reduct, rfl, rfl, head⟩ := actual
  cases head with
  | fork =>
    have no : Code m plan true (.fork _) := (fill_code (b := .val [.poison]) frames rfl code).1
    exact no.elim
  | scheduled step =>
    obtain ⟨running, empty, preserves⟩ := scheduled_head_info programs step
    obtain ⟨before, restore⟩ := fill_code (b := reduct) frames running code
    exact ⟨empty, restore (preserves before)⟩

private theorem source_step_code {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {s s' : Pool} {i : Nat} {e : Source.Expr} {spawned : List Source.Expr}
    (programs : Programs m plan reads) (found : s.threads[i]? = some (.inl e))
    (code : Code m plan true e) (step : Fork.Step m.sourceProgram s i spawned s') :
    spawned = [] ∧ ∀ {out}, s'.threads[i]? = some (.inl out) → Code m plan true out := by
  cases step with
  | run lookup actual =>
    cases Option.some.inj (found.symm.trans lookup)
    obtain ⟨rfl, after⟩ := primitive_code programs code actual
    refine ⟨rfl, ?_⟩
    intro out running
    change (s.threads.set i _ ++ [])[i]? = some (.inl out) at running
    rw [List.append_nil, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at running
    exact code_of_thread after (Option.some.inj running)

private theorem replay_code {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {s s' : Pool} {schedule : List Nat}
    (programs : Programs m plan reads)
    (code : ∀ {e}, s.threads[0]? = some (.inl e) → Code m plan true e)
    (run : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) s schedule s') :
    ∀ {e}, s'.threads[0]? = some (.inl e) → Code m plan true e := by
  induction run with
  | refl => exact code
  | @cons p next last i schedule step tail ih =>
    apply ih
    intro e found
    by_cases selected : i = 0
    · subst i
      obtain ⟨_, lookup⟩ := Fork.Finite.selected_lookup (Fork.empty_step_iff.mpr step)
      exact (source_step_code programs lookup (code lookup) (Fork.empty_step_iff.mpr step)).2 found
    · cases step with
      | run atSlot actual =>
        exact code ((List.getElem?_set_ne selected).symm.trans found)

private theorem replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {s : Slot}
    (programs : Programs m plan reads) (code : ∀ {e}, s.1 = .inl e → Code m plan true e) :
    ReplayNoFork m.sourceProgram s := by
  intro _ last run e spawned next running step
  have initial : ∀ {out}, (runtimePool s).threads[0]? = some (.inl out) → Code m plan true out :=
    fun h => code (Option.some.inj h)
  exact (source_step_code programs (s := runtimePool (.inl e, last.state)) rfl
    (replay_code programs initial run running) step).1

private theorem literal_source_code (m : Model) (plan : List ScopeSite) (old : Sparse.NumericTag) :
    Code m plan true (Allocation.entryExpr (.pointer m.loc old) m.argFS m.argGS false) := by
  simp [Allocation.entryExpr, Allocation.callBody, Allocation.newPlace, Allocation.localBody,
    Allocation.retagPlace, Allocation.callsWith, OpenCall.callExpr, OpenCall.seq, Code]

private theorem call_g_code (m : Model) (plan : List ScopeSite) : Code m plan true (callExpr "g" m.argGS) :=
  ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩

private theorem rest_g_code (m : Model) (plan : List ScopeSite) : Code m plan true m.restGS := by
  simp [PhaseScheduler.Model.restGS, OpenCall.afterG, seq,
    Example18.exit, Code]

private theorem at_g_code (m : Model) (plan : List ScopeSite) : Code m plan true m.atGS :=
  ⟨call_g_code m plan, rest_g_code m plan⟩

private theorem rest_f_code (m : Model) (plan : List ScopeSite) : Code m plan true m.restFS :=
  ⟨⟨trivial, trivial⟩, at_g_code m plan⟩

private theorem tail_code {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Readers.Loop.Scoped.Tail m reads reads t s) {e : Source.Expr} (running : s.1 = .inl e) :
    Code m plan true e := by
  cases phase with
  | f impossible => exact impossible.elim
  | copy =>
    cases running
    exact rest_f_code m plan
  | deref | write =>
    cases running
    exact ⟨⟨trivial, trivial⟩, at_g_code m plan⟩
  | discard =>
    cases running
    exact ⟨trivial, at_g_code m plan⟩
  | g pending _ =>
    cases running
    refine ⟨?_, rest_g_code m plan⟩
    cases pending with
    | flat _ body =>
      cases body with
      | dispatch => exact call_g_code m plan
      | body h => exact flat_code h
    | emptyCall => exact call_g_code m plan
    | emptyResult => trivial
  | cleanup phase =>
    cases phase with
    | cleanup => exact code_of_thread (rest_g_code m plan) running
    | published | exit | ended => cases running; trivial
    | returned => cases running

private theorem entry_code (m : Model) (plan : List ScopeSite) :
    Code m plan true (seq (callExpr "f" m.argFS) m.restFS) :=
  ⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, rest_f_code m plan⟩

private theorem close_code {m : Model} {plan : List ScopeSite} {id : Source.Expr}
    (code : Code m plan true id) : Code m plan true (closeWith id) :=
  ⟨code, trivial⟩

private theorem frames_code {m : Model} {plan : List ScopeSite}
    (scopes : List Callee.Read.Scoped.Protected.Nested.Scope) {e : Source.Expr}
    (code : Code m plan true e) : Code m plan true (Source.fill (frames scopes m.restFS) e) := by
  induction scopes generalizing e with
  | nil => exact ⟨code, rest_f_code m plan⟩
  | cons top scopes ih => exact ih ⟨code, close_code trivial⟩

private theorem waiting_code {m : Model} {plan : List ScopeSite} {node : ScopeSite}
    {todo : List ScopeSite} {call : CallId} {e : Source.Expr}
    (waiting : Waiting node todo call e) (member : node ∈ plan) (remaining : ∀ site ∈ todo, site ∈ plan) :
    Code m plan true e := by
  cases waiting with
  | bind => exact ⟨trivial, with_id_code member trivial (body_code remaining)⟩
  | dispatch => exact with_id_code member trivial (body_code remaining)
  | retag => exact ⟨⟨trivial, trivial⟩, body_code remaining, close_code trivial⟩

private theorem local_code {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Slot} (phase : Local m plan reads t s) {e : Source.Expr} (running : s.1 = .inl e) :
    Code m plan true e := by
  cases phase with
  | dispatch =>
    cases running
    exact entry_code m plan
  | body frame =>
    cases running
    exact frames_code _ (body_code frame.upcoming)
  | pending waiting pending =>
    cases running
    cases pending with
    | opened frame =>
      exact frames_code _ (waiting_code waiting (frame.upcoming _ (by simp))
        (fun site member => frame.upcoming site (List.mem_cons_of_mem _ member)))
  | tagged frame =>
    cases running
    exact frames_code _ ⟨trivial, body_code frame.upcoming, close_code trivial⟩
  | closing =>
    cases running
    exact frames_code _ (close_code trivial)
  | closed =>
    cases running
    exact frames_code _ ⟨trivial, trivial⟩

theorem literal_replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    (programs : Programs m plan reads) (state : Sparse.State) (old : Sparse.NumericTag) :
    ReplayNoFork m.sourceProgram (Scheduled.initial state m.loc old m.argFS m.argGS false) := by
  apply replay_no_fork programs
  intro e running
  cases running
  exact literal_source_code m plan old

theorem phase_replay_in_state {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Slot} (programs : Programs m plan reads) (phase : Phase m plan reads t s)
    (state : Sparse.State) : ReplayNoFork m.sourceProgram (s.1, state) := by
  apply replay_no_fork programs
  intro e running
  rcases phase with localPhase | tail
  · exact local_code localPhase running
  · exact tail_code tail running

/-- A checked entry edge rules out a fork at the current focus. Any
nonempty singleton replay takes that same edge first. -/
private theorem replay_before {program : OpenCall.Program} {e out : Source.Expr}
    {state after : Sparse.State}
    (edge : Source.PrimStep (Allocation.Head program) e state out after [])
    (ordinary : ReplayNoFork program (asThread out, after)) :
    ReplayNoFork program (.inl e, state) := by
  intro schedule last run current spawned next found actual
  cases run with
  | refl =>
    cases Option.some.inj found
    obtain ⟨context, _, _, input, output, rule⟩ := edge
    exact Fork.Finite.empty_of_ready rfl ⟨_, _, out, ⟨context, _, _, input, output, .inl rule⟩, rfl⟩ actual
  | cons first rest =>
    cases first with
    | @run _ _ _ lookup step =>
      have bound := (List.getElem?_eq_some_iff.mp lookup).1
      change _ < 1 at bound
      cases Nat.lt_one_iff.mp bound
      cases Option.some.inj lookup
      obtain ⟨_, primitive, actualThread⟩ := step
      obtain ⟨rfl, rfl⟩ := Scheduled.primitive_unique edge primitive
      cases actualThread
      exact ordinary rest found actual

private theorem prefix_replay {program : OpenCall.Program} {ref cell : Block} {n : Nat}
    {first last : Slot} (pre : Prefix program ref cell n first last)
    (ordinary : ReplayNoFork program last) : ReplayNoFork program first := by
  induction pre with
  | done => exact ordinary
  | advance checked _ ih =>
    obtain ⟨context, _, _, input, output, rule, _⟩ := checked
    exact replay_before ⟨context, _, _, input, output, rule⟩ (ih ordinary)

theorem prefix_replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Slot} {n : Nat} (programs : Programs m plan reads) (pre : PrefixPairFor m (Phase m plan reads) n t s) :
    ReplayNoFork m.sourceProgram s := by
  cases pre with
  | pair _ source phase => exact prefix_replay source (phase_replay_in_state programs phase _)

theorem ordinary_replay {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Pool} (programs : Programs m plan reads) (caller : At m plan reads t s) : OrdinaryReplay m s := by
  obtain ⟨_, thread, _, atS, phase⟩ := caller
  intro actual found
  cases Option.some.inj (atS.symm.trans found)
  exact phase_replay_in_state programs phase _

theorem ordinary_replay_prefix {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Pool} {n : Nat} (programs : Programs m plan reads)
    (caller : AtPrefix m plan reads n t s) : OrdinaryReplay m s := by
  obtain ⟨_, thread, _, atS, pre⟩ := caller
  intro actual found
  cases Option.some.inj (atS.symm.trans found)
  exact prefix_replay_no_fork programs pre

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
