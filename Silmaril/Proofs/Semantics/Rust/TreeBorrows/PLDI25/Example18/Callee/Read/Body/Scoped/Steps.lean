module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding exit
open Example18.Callee.Read (BodyUsing ChildCertificate AccessEffect)
open Example18.Callee.Read.Scoped
open Entry (ownCall initCall)
open Entry.Scheduled (Step)
open Entry.Scheduled.Read (PublicRead)
open OpenCall (Program ScalarRel callExpr seq overwrite)

private theorem fill_plan {program : Program} {s s' : Sparse.State} {a b : Source.Expr}
    (frames : List Source.Frame) (step : Source.PrimStep (Entry.Allocation.Head program) a s b s' []) :
    Source.PrimStep (Entry.Allocation.Head program) (Source.fill frames a) s (Source.fill frames b) s' [] := by
  induction frames generalizing a b with
  | nil => exact step
  | cons frame tail ih => exact ih (Source.prim_step_fill frame step)

theorem checked {program : Program} {s s' : Sparse.State} {a b : Source.Expr}
    (frames : List Source.Frame) (step : Source.PrimStep (Entry.Allocation.Head program) a s b s' []) :
    Step program s (Source.fill frames a) (asThread (Source.fill frames b)) s' ∧
      ∀ {next after}, Step program s (Source.fill frames a) next after →
        next = asThread (Source.fill frames b) ∧ after = s' := by
  have plan := fill_plan frames step
  obtain ⟨k, redex, out, h, j, rule⟩ := plan
  refine ⟨⟨_, ⟨k, redex, out, h, j, .inl rule⟩, rfl⟩, ?_⟩
  rintro next after ⟨_, actual, rfl⟩
  cases Entry.Scheduled.primitive_unique ⟨k, redex, out, h, j, rule⟩ actual
  exact ⟨rfl, rfl⟩

private theorem let_result {program : Program} {s : Sparse.State} {binder : Option String}
    (arg : Source.Result) (body : Source.Expr) :
    Source.PrimStep (Entry.Allocation.Head program) (.letE binder arg.toExpr body) s
      (body.bindResult binder arg) s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (by cases arg <;> rfl)))⟩

theorem bind_id {program : Program} (s : Sparse.State) (child : CallId) (arg : Source.Result) :
    Source.PrimStep (Entry.Allocation.Head program) (opening (.val [.callId child]) arg) s
      (inside child (callExpr "h" arg)) s [] := by
  let body : Source.Expr := .letE (some "nested") (callExpr "h" arg) (seq (.endCall (.var "childCall")) (.var "nested"))
  have step := let_result (program := program) (s := s) (binder := some "childCall") (.val [.callId child]) body
  have eq : body.bindResult (some "childCall") (.val [.callId child]) = inside child (callExpr "h" arg) := by
    have distinct : "nested" ≠ "childCall" := by decide
    cases arg <;> simp [body, Expr.bindResult, inside, seq, callExpr, Result.toExpr, Expr.subst.eq_13,
      Expr.subst.eq_2, Expr.subst.eq_17, Expr.subst.eq_18, Expr.subst.eq_3, Expr.subst.eq_1, distinct]
  rw [eq] at step
  exact step

theorem bind_value {program : Program} (s : Sparse.State) (child : CallId) (value : Sparse.Scalar) :
    Source.PrimStep (Entry.Allocation.Head program) (inside child (.val [value])) s (exit child value) s [] := by
  let body := seq (.endCall (.val [.callId child])) (.var "nested")
  have step := let_result (program := program) (s := s) (binder := some "nested") (.val [value]) body
  have eq : body.bindResult (some "nested") (.val [value]) = exit child value := by
    simp [body, Expr.bindResult, exit, seq, Expr.subst.eq_13, Expr.subst.eq_3, Expr.subst.eq_17, Expr.subst.eq_1, Result.toExpr]
  rw [eq] at step
  exact step

theorem resume {program : Program} (s : Sparse.State) (value : Sparse.Scalar) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.val [.poison]) (.val [value])) s
      (.val [value]) s [] :=
  let_result (binder := none) (.val [.poison]) (.val [value])

theorem dispatch_plan {program : Program} {s : Sparse.State} {child : CallId} {arg : Source.Result}
    {fn : OpenCall.Function} (installed : program "h" = some fn) :
    Source.PrimStep (Entry.Allocation.Head program) (inside child (callExpr "h" arg)) s
      (inside child (fn.apply arg)) s [] :=
  Source.prim_step_fill (.letRhs (some "nested") (seq (.endCall (.val [.callId child])) (.var "nested")))
    (Body.dispatch_head installed)

private theorem running_fill (frames : List Source.Frame) {e : Source.Expr} (running : e.toResult = none) :
    asThread (Source.fill frames e) = .inl (Source.fill frames e) := by
  induction frames generalizing e with
  | nil => simp [asThread, Source.fill, running]
  | cons frame frames ih => exact ih (e := frame.fill e) (by cases frame <;> rfl)

theorem open_and_bind {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {v w : Sparse.Scalar}
    (world : Callee.World writes rel view owners parent tag cell loc phase t s)
    (wfT : Source.StateWF t) (bound : Entry.OwnersBelow owners s.nextTag)
    (sites : ∀ p, reads p → PublicRead view owners loc t s p)
    (framesT framesS : List Source.Frame) :
    let child := s.nextCall
    Concurrent.LocalSteps (Step programT) 2 (.inl (Source.fill framesT (entry (.val [v])))) t
      (asThread (Source.fill framesT (inside child (callExpr "h" (.val [v]))))) (initCall t) ∧
    Concurrent.LocalSteps (Step programS) 2 (.inl (Source.fill framesS (entry (.val [w])))) s
      (asThread (Source.fill framesS (inside child (callExpr "h" (.val [w]))))) (initCall s) ∧
    OpenWorld writes rel view owners parent child tag cell loc phase (initCall t) (initCall s) ∧
    (∀ p, reads p → PublicRead view (ownCall owners child []) loc (initCall t) (initCall s) p) ∧ parent ≠ child := by
  let context (value : Sparse.Scalar) :=
    Source.Frame.letRhs (some "childCall") (.letE (some "nested") (callExpr "h" (.val [value]))
      (seq (.endCall (.var "childCall")) (.var "nested")))
  obtain ⟨edgeT, _, edgeS, held, distinct⟩ := open_focus (programT := programT) (programS := programS)
    world wfT bound (context v :: framesT) (context w :: framesS)
  refine ⟨?_, ?_, held, fun p hp => open_read wfT world.framed.wf (sites p hp), distinct⟩
  · rw [world.framed.related.nextCall] at edgeT ⊢
    change Step programT t (Source.fill framesT (entry (.val [v])))
      (asThread (Source.fill framesT (opening (.val [.callId t.nextCall]) (.val [v])))) (initCall t) at edgeT
    rw [running_fill framesT rfl] at edgeT
    exact .cons edgeT (.cons (checked framesT (bind_id (initCall t) t.nextCall (.val [v]))).1 .refl)
  · change Step programS s (Source.fill framesS (entry (.val [w])))
      (asThread (Source.fill framesS (opening (.val [.callId s.nextCall]) (.val [w])))) (initCall s) at edgeS
    rw [running_fill framesS rfl] at edgeS
    exact .cons edgeS (.cons (checked framesS (bind_id (initCall s) s.nextCall (.val [w]))).1 .refl)

theorem bind_child_return {programT programS : Program} {rel : ScalarRel} {child : CallId}
    {t s : Sparse.State} {v w : Sparse.Scalar} (values : rel v w)
    (framesT framesS : List Source.Frame) :
    Step programT t (Source.fill framesT (inside child (.val [v])))
      (asThread (Source.fill framesT (exit child v))) t ∧
    (∀ {next after}, Step programT t (Source.fill framesT (inside child (.val [v]))) next after →
      next = asThread (Source.fill framesT (exit child v)) ∧ after = t) ∧
    Step programS s (Source.fill framesS (inside child (.val [w])))
      (asThread (Source.fill framesS (exit child w))) s ∧ rel v w :=
  ⟨(checked framesT (bind_value t child v)).1, (checked framesT (bind_value t child v)).2,
    (checked framesS (bind_value s child w)).1, values⟩

theorem dispatch {programT programS : Program} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {child : CallId} {v w : Sparse.Scalar} {t s : Sparse.State}
    (table : ChildCertificate programT programS reads writes rel) (args : rel v w)
    (framesT framesS : List Source.Frame) :
    ∃ bodyT bodyS,
      Step programT t (Source.fill framesT (inside child (callExpr "h" (.val [v]))))
        (asThread (Source.fill framesT (inside child bodyT))) t ∧
      (∀ {next after}, Step programT t (Source.fill framesT (inside child (callExpr "h" (.val [v])))) next after →
        next = asThread (Source.fill framesT (inside child bodyT)) ∧ after = t) ∧
      Step programS s (Source.fill framesS (inside child (callExpr "h" (.val [w]))))
        (asThread (Source.fill framesS (inside child bodyS))) s ∧ BodyUsing reads writes rel bodyT bodyS := by
  obtain ⟨fnS, atS⟩ := table.installed
  obtain ⟨fnT, atT, related⟩ := table.related fnS atS
  obtain ⟨target, unique⟩ := checked framesT (dispatch_plan atT)
  exact ⟨_, _, target, unique, (checked framesS (dispatch_plan atS)).1, related args⟩

theorem effect_reads {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {loc : Location} {t s t' s' : Sparse.State}
    (sites : ∀ p, reads p → PublicRead view owners loc t s p)
    (stores : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (effect : AccessEffect writes rel t s t' s') :
    ∀ p, reads p → PublicRead view owners loc t' s' p := by
  cases effect with
  | pure => exact sites
  | store allowed _ =>
    obtain ⟨_, oldT⟩ := Option.isSome_iff_exists.mp (stores _ allowed).allocatedT
    obtain ⟨_, oldS⟩ := Option.isSome_iff_exists.mp (stores _ allowed).allocatedS
    exact fun p hp => Entry.Interleaved.FinitePools.Readers.overwrite_read oldT oldS (sites p hp)

theorem body_step {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {eT eS : Source.Expr}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (sites : ∀ p, reads p → PublicRead view (ownCall owners child []) loc t s p)
    (related : BodyUsing reads writes rel eT eS) (running : eT.toResult = none)
    (framesT framesS : List Source.Frame) :
    ∃ outT outS t' s',
      Step programT t (Source.fill framesT (inside child eT))
        (asThread (Source.fill framesT (inside child outT))) t' ∧
      (∀ {next after}, Step programT t (Source.fill framesT (inside child eT)) next after →
        next = asThread (Source.fill framesT (inside child outT)) ∧ after = t') ∧
      Step programS s (Source.fill framesS (inside child eS))
        (asThread (Source.fill framesS (inside child outS))) s' ∧
      BodyUsing reads writes rel outT outS ∧ OpenWorld writes rel view owners parent child tag cell loc phase t' s' ∧
      (∀ p, reads p → PublicRead view (ownCall owners child []) loc t' s' p) ∧ AccessEffect writes rel t s t' s' := by
  obtain ⟨outT, outS, t', s', planT, planS, residual, effect, _⟩ := Body.body_plan (programT := programT)
    (programS := programS) (by intro no; cases no) held.world.framed.related sites held.world.writes related running
  let frame := Source.Frame.letRhs (some "nested") (seq (.endCall (.val [.callId child])) (.var "nested"))
  obtain ⟨target, unique⟩ := checked framesT (Source.prim_step_fill frame planT)
  exact ⟨outT, outS, t', s', target, unique, (checked framesS (Source.prim_step_fill frame planS)).1,
    residual, effect_world held effect, effect_reads sites held.world.writes effect, effect⟩

theorem close_and_resume {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {v w : Sparse.Scalar}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (sites : ∀ p, reads p → PublicRead view (ownCall owners child []) loc t s p)
    (values : rel v w) (framesT framesS : List Source.Frame) :
    Concurrent.LocalSteps (Step programT) 2
      (asThread (Source.fill framesT (exit child v))) t
      (asThread (Source.fill framesT (.val [v]))) (closed t child) ∧
    Concurrent.LocalSteps (Step programS) 2
      (asThread (Source.fill framesS (exit child w))) s
      (asThread (Source.fill framesS (.val [w]))) (closed s child) ∧
    Callee.World writes rel view owners parent tag cell loc phase (closed t child) (closed s child) ∧
    (∀ p, reads p → PublicRead view owners loc (closed t child) (closed s child) p) ∧
    (ownCall owners child []).erase child = owners ∧ rel v w := by
  obtain ⟨edgeT, _, edgeS, after, erase, _, _⟩ := explicit_child_close (programT := programT) (programS := programS)
    held (.letRhs none (.val [v]) :: framesT) (.letRhs none (.val [w]) :: framesS)
  have target : asThread (Source.fill framesT (exit child v)) = .inl (Source.fill framesT (exit child v)) := running_fill framesT rfl
  have source : asThread (Source.fill framesS (exit child w)) = .inl (Source.fill framesS (exit child w)) := running_fill framesS rfl
  have resumedT : asThread (Source.fill framesT (seq (.val [.poison]) (.val [v]))) =
      .inl (Source.fill framesT (seq (.val [.poison]) (.val [v]))) := running_fill framesT rfl
  have resumedS : asThread (Source.fill framesS (seq (.val [.poison]) (.val [w]))) =
      .inl (Source.fill framesS (seq (.val [.poison]) (.val [w]))) := running_fill framesS rfl
  refine ⟨?_, ?_, after, fun p hp => close_read held.empty (sites p hp), erase, values⟩
  · rw [target]
    exact .cons edgeT (resumedT.symm ▸ .cons (checked framesT (resume (closed t child) v)).1 .refl)
  · rw [source]
    exact .cons edgeS (resumedS.symm ▸ .cons (checked framesS (resume (closed s child) w)).1 .refl)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
