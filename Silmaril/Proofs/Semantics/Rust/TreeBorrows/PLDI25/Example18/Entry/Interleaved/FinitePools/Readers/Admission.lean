module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Code
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Peers

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Admission project_safe)
open Example18.Entry.Scheduled.Read (FinitePoolCode ReaderTables finite_pool_run)
open PhaseScheduler (Model runtimePool)
open Concurrent (PoolSafe)

theorem restrict_safeUsing {program : OpenCall.Program} {source : Pool} {depth : Bool}
    (closes : ∀ {e : Source.Expr} {s s' : Sparse.State} {next : Thread}, Scheduled.Read.FiniteCodeAt depth e →
      Scheduled.Step program s e next s' → ∀ out, next = .inl out → Scheduled.Read.FiniteCodeAt depth out) (code : Scheduled.Read.FinitePoolCodeAt depth source)
    (safe : PoolSafe (Scheduled.Step program) source) : PoolSafe (Activation.Step program) source := by
  intro schedule last run i expr lookup
  have actual := Scheduled.Adequacy.lift_run run
  have after : Scheduled.Read.FinitePoolCodeAt depth last := by
    clear run safe lookup
    induction actual with
    | refl => exact code
    | @cons start _ _ selected _ head tail ih =>
      cases head with
      | @run e next state atHead step =>
        apply ih
        intro j expr found
        change (start.threads.set selected next)[j]? = some (.inl expr) at found
        by_cases same : selected = j
        · subst j
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atHead).1] at found
          exact closes (code atHead) step expr (Option.some.inj found)
        · rw [List.getElem?_set_ne same] at found
          exact code found
  obtain ⟨next, state, step⟩ := safe actual lookup
  exact ⟨next, state, Scheduled.Read.finite_coveredAt (after lookup) step⟩

theorem restrict_safe {program : OpenCall.Program} {pF pG : Sparse.Place} {source : Pool}
    (tables : ReaderTables program pF pG) (code : FinitePoolCode source)
    (safe : PoolSafe (Scheduled.Step program) source) : PoolSafe (Activation.Step program) source := by
  intro schedule last run i expr lookup
  have actual := Scheduled.Adequacy.lift_run run
  have after : FinitePoolCode last := (finite_pool_run tables code actual).1
  obtain ⟨next, state, step⟩ := safe actual lookup
  exact ⟨next, state, Scheduled.Aliases.Read.Termination.finite_covered (after lookup) step⟩

theorem singleton_safe {program : OpenCall.Program} {pF pG : Sparse.Place} {source : Pool}
    {i : Nat} {thread : Thread}
    (tables : ReaderTables program pF pG) (code : FinitePoolCode source)
    (safe : PoolSafe (Scheduled.Step program) source) (lookup : source.threads[i]? = some thread) :
    PoolSafe (Activation.Step program) (runtimePool (thread, source.state)) :=
  project_safe lookup (restrict_safe tables code safe)

theorem admission {m : Model} {pF pG : Sparse.Place} (tables : ReaderTables m.sourceProgram pF pG) :
    Admission m FinitePoolCode where
  entry lookup frames := Scheduled.Aliases.Read.Termination.source_frames_code frames
    (by
      intro expr found
      have equal := Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
      subst expr
      exact Scheduled.Read.reader_code (Or.inl rfl) (p := pF) (value := .poison)
        (Scheduled.Read.after_f_code _ _ _ false) 4)
  closes code run := (finite_pool_run tables code run).1
  restrictSafe := restrict_safe tables

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
