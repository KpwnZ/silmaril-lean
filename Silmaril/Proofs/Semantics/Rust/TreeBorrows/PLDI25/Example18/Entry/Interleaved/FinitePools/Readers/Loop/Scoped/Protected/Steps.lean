module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding exit
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open Callee.Read.Scoped (inside exit)
open Callee.Read.Scoped.Protected (redex)
open PhaseScheduler (Model Slot)
open OpenCall (seq callExpr)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked dispatch_plan bind_value resume)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head bind_head)

theorem bind_id {program : OpenCall.Program} (s : Sparse.State) (child : CallId) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "childCall") (.val [.callId child]) (callAndClose (.var "childCall"))) s
      (inside child (callExpr "h" (.val [.callId child]))) s [] := by
  have eq : (callAndClose (.var "childCall")).bindResult (some "childCall") (.val [.callId child]) =
      inside child (callExpr "h" (.val [.callId child])) := by
    have different : "nested" ≠ "childCall" := by decide
    change (callAndClose (.var "childCall")).subst "childCall" (.val [.callId child]) = _
    simp only [callAndClose, inside, callExpr, seq, Result.toExpr, Expr.subst.eq_13,
      Expr.subst.eq_2, Expr.subst.eq_17, Expr.subst.eq_3, Expr.subst.eq_1, Option.some.injEq, different,
      reduceCtorEq, ite_false, ite_true]
  rw [← eq]
  exact ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [.callId child]) rfl))⟩

private theorem planned {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {eT eS a b : Source.Expr}
    (target : Source.PrimStep (Allocation.Head m.targetProgram) eT t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) eS s b s [])
    (after : Phase m borrow reads (.inl (seq a m.restFT), t) (.inl (seq b m.restFS), s)) :
    Advance m borrow reads t s (seq eT m.restFT) (seq eS m.restFS) :=
  let ⟨stepT, unique⟩ := checked [.letRhs none m.restFT] target
  let stepS := (checked [.letRhs none m.restFS] source).1
  ⟨_, _, _, _, stepT, unique, stepS, after, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private theorem empty_advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} {e : Source.Expr} (programs : Programs m borrow reads)
    (stage : BeforeRetag borrow child e) (held : EmptyFrame m borrow reads child t s) :
    Advance m borrow reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | bindId =>
    exact planned (bind_id t child) (bind_id s child) (.inl (.empty .dispatch held))
  | dispatch =>
    obtain ⟨_, _, lookupT, lookupS, applyBody⟩ := programs.h
    obtain ⟨atT, atS⟩ := applyBody child
    have target := dispatch_plan (child := child) (s := t) (arg := .val [.callId child]) lookupT
    have source := dispatch_plan (child := child) (s := s) (arg := .val [.callId child]) lookupS
    rw [atT] at target
    rw [atS] at source
    exact planned target source (.inl (.empty .retag held))
  | retag =>
    let context := Source.Frame.letRhs (some "nested") (seq (.endCall (.val [.callId child])) (.var "nested"))
    obtain ⟨target, unique, source, live⟩ := Callee.Read.Scoped.Protected.acquire
      held.frame.world held.targetWF held.site held.bounds
      [context, .letRhs none m.restFT] [context, .letRhs none m.restFS]
    refine ⟨_, _, _, _, target, unique, source, .inl (.live .bindResult (acquired_frame programs held live)), ?_⟩
    intro p apart
    exact ⟨⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩, ⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩⟩

private theorem live_advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {via : Sparse.NumericTag} {t s : Sparse.State} {e : Source.Expr} (programs : Programs m borrow reads)
    (stage : AfterRetag borrow child via e) (held : LiveFrame m borrow reads child via t s) :
    Advance m borrow reads t s (seq e m.restFT) (seq e m.restFS) := by
  let result := Sparse.Scalar.pointer borrow.location via
  cases stage with
  | bindResult =>
    exact planned (bind_value t child result) (bind_value s child result) (.inl (.live .close held))
  | close =>
    obtain ⟨target, unique, source, _, _, _, _⟩ := Callee.Read.Scoped.Protected.close held.world
      [.letRhs none (.val [result]), .letRhs none m.restFT] [.letRhs none (.val [result]), .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.resume (closed_frame programs held)),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m borrow reads)
    (phase : Local m borrow reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m borrow reads t.2 s.2 eT eS := by
  cases phase with
  | @dispatch t s held =>
    cases runT
    cases runS
    obtain ⟨_, _, lookupT, lookupS, applyT, applyS⟩ := programs.f
    have target := dispatch_head (s := t) (arg := m.argFT) lookupT
    have source := dispatch_head (s := s) (arg := m.argFS) lookupS
    rw [applyT] at target
    rw [applyS] at source
    exact planned target source (.inl (.opening held))
  | opening held =>
    cases runT
    cases runS
    let context := Source.Frame.letRhs (some "childCall") (callAndClose (.var "childCall"))
    obtain ⟨target, unique, source, opened⟩ := open_frame held
      [context, .letRhs none m.restFT] [context, .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.empty .bindId opened),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | empty stage held =>
    cases runT
    cases runS
    exact empty_advance programs stage held
  | live stage held =>
    cases runT
    cases runS
    exact live_advance programs stage held
  | @resume t s via held =>
    cases runT
    cases runS
    exact planned (resume t (.pointer borrow.location via)) (resume s (.pointer borrow.location via)) (.inl (.result held))
  | @result t s via held =>
    cases runT
    cases runS
    let result := Sparse.Scalar.pointer borrow.location via
    obtain ⟨target, unique⟩ := checked [] (bind_head (program := m.targetProgram) (s := t)
      (v := result) (binder := none) (body := m.restFT))
    have source := (checked [] (bind_head (program := m.sourceProgram) (s := s)
      (v := result) (binder := none) (body := m.restFS))).1
    exact ⟨_, _, _, _, target, unique, source, .inr (.copy held), fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem source_running {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m borrow reads t s) : ∃ eS, s.1 = .inl eS := by
  cases phase <;> exact ⟨_, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
