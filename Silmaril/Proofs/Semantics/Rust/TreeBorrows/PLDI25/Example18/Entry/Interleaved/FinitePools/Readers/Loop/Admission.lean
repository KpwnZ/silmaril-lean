module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop
open PhaseScheduler (Model runtimePool)
open Concurrent (PoolSteps PoolSafe)
open Scheduled.Read (FiniteCodeAt FinitePoolCodeAt ReaderTables)

theorem caller_closesUsing {program : OpenCall.Program} {depth : Bool} {before after : Pool}
    {schedule : List Nat}
    (closes : ∀ {e : Source.Expr} {s s' : Sparse.State} {next : Thread}, FiniteCodeAt depth e →
      Scheduled.Step program s e next s' → ∀ out, next = .inl out → FiniteCodeAt depth out)
    (code : CallerCodeAt depth before) (run : PoolSteps (Scheduled.Step program) before schedule after) :
    CallerCodeAt depth after := by
  induction run with
  | refl => exact code
  | @cons start _ _ i _ chosen _ ih =>
    cases chosen with
    | @run e next state lookup step =>
      apply ih
      intro out found
      change (start.threads.set i next)[0]? = some (.inl out) at found
      by_cases selected : i = 0
      · subst i
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1] at found
        exact closes (code lookup) step out (Option.some.inj found)
      · rw [List.getElem?_set_ne selected] at found
        exact code found

theorem caller_safeUsing {program : OpenCall.Program} {depth : Bool} {source : Pool} {thread : Thread}
    (closes : ∀ {e : Source.Expr} {s s' : Sparse.State} {next : Thread}, FiniteCodeAt depth e →
      Scheduled.Step program s e next s' → ∀ out, next = .inl out → FiniteCodeAt depth out) (code : CallerCodeAt depth source)
    (safe : PoolSafe (Scheduled.Step program) source) (lookup : source.threads[0]? = some thread) :
    PoolSafe (Activation.Step program) (runtimePool (thread, source.state)) := by
  have projected : PoolSafe (Scheduled.Step program) (runtimePool (thread, source.state)) :=
    project_safe lookup safe
  have singleton : FinitePoolCodeAt depth (runtimePool (thread, source.state)) := by
    intro i e found
    cases i with
    | zero =>
      have eq : thread = .inl e := Option.some.inj found
      exact code (lookup.trans (congrArg some eq))
    | succ i => simp [runtimePool] at found
  intro schedule last run i e atSlot
  exact Readers.restrict_safeUsing closes singleton projected run atSlot

theorem caller_closes {program : OpenCall.Program} {pF pG : Sparse.Place} {before after : Pool}
    {schedule : List Nat} (tables : ReaderTables program pF pG)
    (code : CallerCode before) (run : PoolSteps (Scheduled.Step program) before schedule after) :
    CallerCode after :=
  caller_closesUsing (fun h step => (Scheduled.Read.finite_step tables h step).1) code run

theorem admission {m : Model} {pF pG p : Sparse.Place} {v w : Sparse.Scalar}
    (tables : ReaderTables m.sourceProgram pF pG) : CallerAdmission m (Peers m.scalarRel p v w) CallerCode where
  entry lookup _ := by
    intro expr found
    have equal := Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
    subst_vars
    exact Scheduled.Read.reader_code (Or.inl rfl) (p := pF) (value := .poison)
      (Scheduled.Read.after_f_code _ _ _ false) 4
  closes := caller_closes tables
  callerSafe := caller_safeUsing (fun h step => (Scheduled.Read.finite_step tables h step).1)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop
