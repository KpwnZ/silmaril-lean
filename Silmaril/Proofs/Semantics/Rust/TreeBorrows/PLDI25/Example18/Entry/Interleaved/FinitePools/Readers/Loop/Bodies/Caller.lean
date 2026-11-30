module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (CallAdvance ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers CallerCode)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
open PhaseScheduler (Model)
open Scheduled.Read (FiniteCode)
open Callee.Read (CallCertificateUsing PendingUsing AccessEffect)
open OpenCall (callExpr overwrite)
open PhaseScheduler.Peer (Keeps StablePermit)

theorem overwrite_keeps_iff {p : Sparse.Place} {state : Sparse.State}
    {loc : Location} {value : Sparse.Scalar} :
    Keeps p state (overwrite state loc value) ↔ p.location ≠ loc ∨ state.heap p.location = some value := by
  by_cases equal : p.location = loc
  · simp only [equal, ne_eq, not_true_eq_false, false_or]
    exact ⟨fun kept => (by simpa [overwrite, equal] using kept.heap.symm),
      fun h => ⟨by simp [overwrite, equal, h], rfl⟩⟩
  · exact ⟨fun _ => .inl equal, fun _ => ⟨by simp [overwrite, equal], rfl⟩⟩

theorem preserve_peer_permits {m : Model} {t s t' s' : Sparse.State}
    (effect : AccessEffect m.allowed m.scalarRel t s t' s')
    {p : Sparse.Place} (target : StablePermit p t) (source : StablePermit p s) :
    StablePermit p t' ∧ StablePermit p s' := by
  cases effect with
  | pure => exact ⟨target, source⟩
  | store => exact ⟨overwrite_permit target _ _, overwrite_permit source _ _⟩

private theorem advance {m : Model} {name : String} {places : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {view : HeapletView} {frame : Sparse.State → Sparse.State → Prop}
    (known : name = "f" ∨ name = "g")
    (tables : CallCertificateUsing m.targetProgram m.sourceProgram name places m.allowed m.scalarRel)
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (runT : restT.toResult = none) (runS : restS.toResult = none)
    (world : StateRel m.scalarRel view m.owners t s)
    (ready : ReadSites places view m.owners m.loc t s)
    (writes : ∀ p, m.allowed p → Callee.PublicStore view m.owners m.loc t s p)
    (held : frame t s)
    (transport : ∀ {p v w oldT oldS}, m.allowed p → m.scalarRel v w →
      t.heap p.location = some oldT → s.heap p.location = some oldS →
      frame (overwrite t p.location v) (overwrite s p.location w))
    (pending : PendingUsing places m.allowed m.scalarRel name argT argS eT eS) :
    CallAdvance m (PendingUsing places m.allowed m.scalarRel name argT argS) frame restT restS eT eS t s := by
  obtain ⟨nextT, nextS, t', s', target, unique, source, after, effect, _⟩ :=
    Callee.Read.body_step_with_stores known tables codeT codeS world ready writes pending
  refine ⟨nextT, nextS, t', s', target, fun actual => unique
    ((Scheduled.activation_step_iff ⟨_, _, target⟩).mpr actual), source, ?_, ?_⟩
  · cases after with
    | running body => exact .same (.body body)
    | resumed => rw [asThread, runT, asThread, runS]; exact .done
  · cases effect with
    | pure => exact ⟨held, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    | @store p v w allowed values =>
      obtain ⟨_, atT⟩ := Option.isSome_iff_exists.mp (writes p allowed).allocatedT
      obtain ⟨_, atS⟩ := Option.isSome_iff_exists.mp (writes p allowed).allocatedS
      refine ⟨transport allowed values atT atS, ?_⟩
      intro peer policy
      have apart : peer.location ≠ p.location :=
        fun same => policy.callees p allowed (congrArg Prod.fst same)
      exact ⟨overwrite_keeps_iff.mpr (.inl apart), overwrite_keeps_iff.mpr (.inl apart)⟩

theorem caller {m : Model} {placesF placesG : Sparse.Place → Prop} (programs : Programs m placesF placesG) :
    Caller m (Phase m placesF placesG) := by
  apply Readers.callerUsing
  refine ⟨fun p hp => (programs.storeSite p hp).protectedBlock, programs.zero, .dispatch, ?_, ?_⟩
  · intro _ _ _ _ held pending
    exact advance (Or.inl rfl) programs.f (Scheduled.Read.after_f_code _ _ _ true)
      (Scheduled.Read.after_f_code _ _ _ false) rfl rfl held.held.world.framed.related held.f held.held.world.writes held
      (fun {p} _ _ _ _ allowed values atT atS =>
        Readers.overwrite_reserved_sites (programs.storeSite p allowed) values atT atS held) pending
  · intro _ _ _ _ held pending
    exact advance (Or.inr rfl) programs.g (Scheduled.Read.after_g_code _ _ true)
      (Scheduled.Read.after_g_code _ _ false) rfl rfl held.held.world.framed.related held.g held.held.world.writes held
      (fun {p} _ _ _ _ allowed values atT atS =>
        Readers.overwrite_active_sites (programs.storeSite p allowed) values atT atS held) pending

private theorem source_dispatch {m : Model} {placesF placesG : Sparse.Place → Prop}
    (programs : Programs m placesF placesG) {name : String} {fn : OpenCall.Function} {arg : Source.Result}
    (installed : m.sourceProgram name = some fn) (code : FiniteCode (callExpr name arg)) :
    FiniteCode (fn.apply arg) := by
  have possible : name = "f" ∨ name = "g" := by
    simpa only [callExpr, FiniteCode, Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq,
      and_true] using code.1
  have preserves {name : String} {places : Sparse.Place → Prop}
      (pair : CallCertificateUsing m.targetProgram m.sourceProgram name places m.allowed m.scalarRel)
      (atName : m.sourceProgram name = some fn) :=
    let ⟨_, _, bodies⟩ := pair.related fn atName
    (Callee.Read.body_code (bodies arg arg)).2
  rcases possible with rfl | rfl
  · exact preserves programs.f installed
  · exact preserves programs.g installed

theorem admission {m : Model} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place} {v w : Sparse.Scalar}
    (programs : Programs m placesF placesG) : CallerAdmission m (Peers m.scalarRel spin v w) CallerCode := by
  have closes {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
      (code : FiniteCode e) (step : Scheduled.Step m.sourceProgram s e next s') :
      ∀ out, next = .inl out → FiniteCode out :=
    Scheduled.Read.finite_closes (fun _ _ _ => source_dispatch programs) code step
  refine ⟨?_, Loop.caller_closesUsing closes, Loop.caller_safeUsing closes⟩
  intro _ _ _ lookup _ expr found
  have eq := Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
  subst expr
  exact Scheduled.Read.reader_code (Or.inl rfl) (p := m.cell) (value := .poison)
    (Scheduled.Read.after_f_code _ _ _ false) 4

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
