module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Admission

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReaderAdvance ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers CallerCode)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
open PhaseScheduler (Model)
open Scheduled.Read (FiniteCode)
open Callee.Read (CallCertificate Pending)
open OpenCall (Program ScalarRel callExpr)

private theorem advance {programT programS : Program} {name : String} {places : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (known : name = "f" ∨ name = "g") (tables : CallCertificate programT programS name places rel)
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (runT : restT.toResult = none) (runS : restS.toResult = none)
    (world : StateRel rel view owners t s) (ready : ReadSites places view owners loc t s)
    (pending : Pending places rel name argT argS eT eS) :
    ReaderAdvance programT programS (Pending places rel name argT argS) restT restS eT eS t s := by
  obtain ⟨nextT, nextS, target, unique, source, after⟩ :=
    Callee.Read.body_step known tables codeT codeS world ready pending
  refine ⟨nextT, nextS, target, fun actual => unique
    ((Scheduled.activation_step_iff ⟨_, _, target⟩).mpr actual), source, ?_⟩
  cases after with
  | running body => exact .same (.body body)
  | resumed => rw [asThread, runT, asThread, runS]; exact .done

theorem caller {m : Model} {placesF placesG : Sparse.Place → Prop} (programs : Programs m placesF placesG) :
    Caller m (Phase m placesF placesG) := by
  apply Readers.callerUsing
  refine ⟨programs.otherBlock, programs.zero, .dispatch, ?_, ?_⟩
  · intro _ _ _ _ held pending
    exact advance (Or.inl rfl) programs.f (Scheduled.Read.after_f_code _ _ _ true)
      (Scheduled.Read.after_f_code _ _ _ false) rfl rfl held.held.world.framed.related held.f pending
  · intro _ _ _ _ held pending
    exact advance (Or.inr rfl) programs.g (Scheduled.Read.after_g_code _ _ true)
      (Scheduled.Read.after_g_code _ _ false) rfl rfl held.held.world.framed.related held.g pending

private theorem source_dispatch {m : Model} {placesF placesG : Sparse.Place → Prop}
    (programs : Programs m placesF placesG) {name : String} {fn : OpenCall.Function} {arg : Source.Result}
    (installed : m.sourceProgram name = some fn) (code : FiniteCode (callExpr name arg)) :
    FiniteCode (fn.apply arg) := by
  have possible : name = "f" ∨ name = "g" := by
    simpa only [callExpr, FiniteCode, Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq,
      and_true] using code.1
  have preserves {name : String} {places : Sparse.Place → Prop}
      (pair : CallCertificate m.targetProgram m.sourceProgram name places m.scalarRel)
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
