module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.World

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding exit
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies (overwrite_keeps_iff)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
open Callee.Read (BodyUsing AccessEffect)
open Callee.Read.Scoped (entry opening inside exit closed)
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps Policy)
open OpenCall (seq callExpr)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked bind_id resume)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head bind_head)

private theorem keeps_self (p : Sparse.Place) (s : Sparse.State) : Keeps p s s := ⟨rfl, rfl⟩

private theorem keeps_effect {m : Model} {t s t' s' : Sparse.State}
    (effect : AccessEffect m.allowed m.scalarRel t s t' s') :
    ∀ p, Policy m p → Keeps p t t' ∧ Keeps p s s' := by
  cases effect with
  | pure => exact fun p _ => ⟨keeps_self p t, keeps_self p s⟩
  | @store place _ _ stored _ =>
    intro p policy
    have apart : p.location ≠ place.location :=
      fun eq => policy.callees place stored (congrArg Prod.fst eq)
    exact ⟨overwrite_keeps_iff.mpr (.inl apart), overwrite_keeps_iff.mpr (.inl apart)⟩

private theorem planned {m : Model} {placesF placesG : Sparse.Place → Prop}
    {t s : Sparse.State} {eT eS a b : Source.Expr}
    (target : Source.PrimStep (Allocation.Head m.targetProgram) eT t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) eS s b s [])
    (after : Phase m placesF placesG (.inl (seq a m.restFT), t) (.inl (seq b m.restFS), s)) :
    Advance m placesF placesG t s (seq eT m.restFT) (seq eS m.restFS) :=
  let ⟨stepT, unique⟩ := checked [.letRhs none m.restFT] target
  let stepS := (checked [.letRhs none m.restFS] source).1
  ⟨_, _, _, _, stepT, unique, stepS, after, fun p _ => ⟨keeps_self p t, keeps_self p s⟩⟩

private theorem body_running_or_returned {m : Model} {reads : Sparse.Place → Prop} {eT eS : Source.Expr}
    (related : BodyUsing reads m.allowed m.scalarRel eT eS) :
    eT.toResult = none ∨ ∃ v w, eT = .val [v] ∧ eS = .val [w] ∧ m.scalarRel v w := by
  cases related with
  | ret h => exact .inr ⟨_, _, rfl, rfl, h⟩
  | _ => exact .inl rfl

private theorem child_advance {m : Model} {placesF placesG : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} {eT eS : Source.Expr}
    (programs : Programs m placesF placesG) (held : OpenFrame m placesF placesG child t s)
    (childPhase : InChild m placesF child eT eS) :
    Advance m placesF placesG t s (seq eT m.restFT) (seq eS m.restFS) := by
  cases childPhase with
  | bindId values =>
    exact planned (bind_id t child _) (bind_id s child _) (.inl (.child (.dispatch values) held))
  | dispatch args =>
    obtain ⟨_, _, target, unique, source, related⟩ :=
      Callee.Read.Scoped.dispatch (child := child) programs.child args [.letRhs none m.restFT] [.letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.child (.running related) held),
      fun p _ => ⟨keeps_self p t, keeps_self p s⟩⟩
  | running related =>
    rcases body_running_or_returned related with running | ⟨_, _, rfl, rfl, values⟩
    · obtain ⟨_, _, _, _, target, unique, source, residual, _, _, effect⟩ :=
        Callee.Read.Scoped.body_step (programT := m.targetProgram) (programS := m.sourceProgram)
          held.world held.reads related running [.letRhs none m.restFT] [.letRhs none m.restFS]
      exact ⟨_, _, _, _, target, unique, source, .inl (.child (.running residual) (effect_open programs held effect)),
        keeps_effect effect⟩
    · obtain ⟨target, unique, source, _⟩ := Callee.Read.Scoped.bind_child_return
        (programT := m.targetProgram) (programS := m.sourceProgram) (t := t) (s := s)
        (child := child) values [.letRhs none m.restFT] [.letRhs none m.restFS]
      exact ⟨_, _, _, _, target, unique, source, .inl (.child (.exit values) held),
        fun p _ => ⟨keeps_self p t, keeps_self p s⟩⟩
  | @exit v w values =>
    obtain ⟨target, unique, source, _, _, _, _⟩ := Callee.Read.Scoped.explicit_child_close
      (programT := m.targetProgram) (programS := m.sourceProgram)
      held.world [.letRhs none (.val [v]), .letRhs none m.restFT] [.letRhs none (.val [w]), .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.resume values held.parent),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private def openFrames (value : Sparse.Scalar) (rest : Source.Expr) : List Source.Frame :=
  [.letRhs (some "childCall") (.letE (some "nested") (callExpr "h" (.val [value]))
    (seq (.endCall (.var "childCall")) (.var "nested"))), .letRhs none rest]

theorem advance {m : Model} {placesF placesG : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m placesF placesG)
    (phase : Local m placesF placesG t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m placesF placesG t.2 s.2 eT eS := by
  cases phase with
  | @dispatch t s held =>
    cases runT
    cases runS
    obtain ⟨_, _, _, _, atT, atS, appliedT, appliedS, args⟩ := programs.f
    have target := dispatch_head (s := t) (arg := m.argFT) atT
    have source := dispatch_head (s := s) (arg := m.argFS) atS
    rw [appliedT] at target
    rw [appliedS] at source
    exact planned target source (.inl (.opening args held))
  | @opening t s v w values held =>
    cases runT
    cases runS
    obtain ⟨target, unique, source, frame⟩ := open_frame held (openFrames v m.restFT) (openFrames w m.restFS)
    exact ⟨_, _, _, _, target, unique, source, .inl (.child (.bindId values) frame),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | child pending held =>
    cases runT
    cases runS
    exact child_advance programs held pending
  | @resume t s v w values held =>
    cases runT
    cases runS
    exact planned (resume t v) (resume s w) (.inl (.result values held))
  | @result t s v w _ held =>
    cases runT
    cases runS
    obtain ⟨target, unique⟩ := checked [] (bind_head (program := m.targetProgram) (s := t)
      (v := v) (binder := none) (body := m.restFT))
    have source := (checked [] (bind_head (program := m.sourceProgram) (s := s)
      (v := w) (binder := none) (body := m.restFS))).1
    exact ⟨_, _, _, _, target, unique, source, .inr (.copy held),
      fun p _ => ⟨keeps_self p t, keeps_self p s⟩⟩

theorem source_running {m : Model} {placesF placesG : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m placesF placesG t s) : ∃ eS, s.1 = .inl eS := by
  cases phase <;> exact ⟨_, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
