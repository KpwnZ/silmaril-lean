module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Code
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Peers
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Entry

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read

open PhaseScheduler (runtimePool)
open Concurrent (PoolSteps PoolSafe FairDiverges)
open Entry (RootWithAliases OwnersBelow)
open Entry.Interleaved.FinitePools (Footprint Frames)

/-- Every actual scheduled reduction in the finite caller grammar stays in
that grammar and decreases the rank by exactly one. -/
theorem finite_step {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (actual : Step program s e next s') :
    (∀ out, next = .inl out → FiniteCode out) ∧ threadRank next + 1 = codeRank e :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_step
    tables code actual

/-- A finite caller step decreases the rank when each admitted dispatch does. -/
theorem finite_step_of_dispatch {program : OpenCall.Program}
    (dispatch : ∀ name fn arg, program name = some fn → FiniteCode (OpenCall.callExpr name arg) →
      FiniteCode (fn.apply arg) ∧ codeRank (fn.apply arg) < codeRank (OpenCall.callExpr name arg))
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (actual : Step program s e next s') :
    (∀ out, next = .inl out → FiniteCode out) ∧ threadRank next < codeRank e :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_step_of_dispatch dispatch code actual

/-- Closure of the caller grammar only needs the installed bodies to
belong to that grammar. Their lengths need not match the single-read budget. -/
theorem finite_closes {program : OpenCall.Program}
    (dispatch : ∀ name fn arg, program name = some fn → FiniteCode (OpenCall.callExpr name arg) →
      FiniteCode (fn.apply arg))
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (actual : Step program s e next s') :
    ∀ out, next = .inl out → FiniteCode out :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_closes
    dispatch code actual

/-- Every actual combined-runtime transition from the admitted caller
grammar is also a step of the post-entry semantics. -/
theorem finite_covered {program : OpenCall.Program} {e : Source.Expr} {s s' : Sparse.State}
    {next : Thread} (code : FiniteCode e) (step : Step program s e next s') :
    Activation.Step program s e next s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_covered code step

/-- The selected caller grammar is closed under certified table dispatch
for either admitted set of call names. -/
theorem finite_closesAt {program : OpenCall.Program} {nested : Bool}
    (dispatch : ∀ name fn arg, program name = some fn → FiniteCodeAt nested (OpenCall.callExpr name arg) →
      FiniteCodeAt nested (fn.apply arg))
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCodeAt nested e) (actual : Step program s e next s') :
    ∀ out, next = .inl out → FiniteCodeAt nested out :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_closesAt
    dispatch code actual

theorem finite_coveredAt {program : OpenCall.Program} {nested : Bool} {e : Source.Expr} {s s' : Sparse.State}
    {next : Thread} (code : FiniteCodeAt nested e) (step : Step program s e next s') :
    Activation.Step program s e next s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_coveredAt code step

theorem outer_call_code (depth : Bool) {name : String} (known : name = "f" ∨ name = "g")
    (arg : Source.Result) : FiniteCodeAt depth (OpenCall.callExpr name arg) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.outer_call_code depth known arg

theorem after_g_codeAt (depth : Bool) (cell : Sparse.Place) (call : CallId) (side : Bool) :
    FiniteCodeAt depth (OpenCall.afterG cell call side) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.after_g_codeAt depth cell call side

theorem after_f_codeAt (depth : Bool) (cell : Sparse.Place) (call : CallId) (argG : Source.Result) (side : Bool) :
    FiniteCodeAt depth (OpenCall.afterF cell call argG side) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.after_f_codeAt depth cell call argG side

/-- All four ranked reader redexes and the resumed continuation are admitted. -/
theorem reader_code {name : String} (known : name = "f" ∨ name = "g")
    {p : Sparse.Place} {arg : Source.Result} {rest : Source.Expr} {value : Sparse.Scalar}
    (tail : FiniteCode rest) (rank : Nat) :
    FiniteCode (namedReaderExpr name p arg rest value rank) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.reader_code
    known tail rank

/-- The literal post-g suffix is admitted on both sides. -/
theorem after_g_code (cell : Sparse.Place) (call : CallId) (side : Bool) :
    FiniteCode (OpenCall.afterG cell call side) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.after_g_code
    cell call side

/-- The literal activation and its reader/cleanup continuation are admitted. -/
theorem after_f_code (cell : Sparse.Place) (call : CallId) (argG : Source.Result) (side : Bool) :
    FiniteCode (OpenCall.afterF cell call argG side) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.after_f_code
    cell call argG side

/-- The installed readers supply the two literal dispatch bodies. -/
theorem installed_tables (program : OpenCall.Program) (pF pG : Sparse.Place) :
    ReaderTables (installReaders program pF pG) pF pG :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.installed_tables
    program pF pG

/-- An actual schedule on the original physical pool subtracts its length
from the sum of the thread ranks. -/
theorem finite_pool_run {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {t t' : Pool} {schedule : List Nat}
    (code : FinitePoolCode t) (run : PoolSteps (Step program) t schedule t') :
    FinitePoolCode t' ∧ poolRank t' + schedule.length = poolRank t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.finite_pool_run
    tables code run

/-- A finite bound on all schedules excludes infinitely many nonempty
rounds, independently of active-slot coverage. -/
theorem no_fair_of_bound {program : OpenCall.Program} {a : Pool} {budget : Nat}
    (bounded : SelectionBound program a budget) : ¬ FairDiverges (Step program) a :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.no_fair_of_bound
    bounded

/-- Reuse the existing physical peer frames and store scripts with a caller
in the finite reader grammar. This bounds every interleaving on both pools. -/
theorem fixed_peers_bounded {programT programS : OpenCall.Program} {pF pG : Sparse.Place}
    {rel : OpenCall.ScalarRel} {footprints : List Footprint} {t s : Pool}
    (tablesT : ReaderTables programT pF pG) (tablesS : ReaderTables programS pF pG)
    (frames : Frames rel footprints t s)
    (callerT : ∀ e, t.threads[0]? = some (.inl e) → FiniteCode e)
    (callerS : ∀ e, s.threads[0]? = some (.inl e) → FiniteCode e) :
    SelectionBound programT t (poolRank t) ∧ SelectionBound programS s (poolRank s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.fixed_peers_bounded
    tablesT tablesS frames callerT callerS

/-- All actual schedules from literal InitCall have length at most 28 on
the target and 32 on the source. The bound needs the entry and f read
certificate even when a later operation gets stuck. -/
theorem init_call_two_readers_bounded {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) :
    SelectionBound (installReaders programT pF pG) (runtimePool (initial t loc old argFT argGT true)) 28 ∧
    SelectionBound (installReaders programS pF pG) (runtimePool (initial s loc old argFS argGS false)) 32 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.init_call_two_readers_bounded
    related wfT wfS rootT rootS publicByte bounds readerF

/-- Transfer target safety, all target returns and the fair-divergence
observation from aligned literal aliased InitCall pools. The checked
schedule bound excludes target fair divergence for these bodies. -/
theorem init_call_two_readers_adequacy {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step (installReaders programS pF pG))
      (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block,
      let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
        scalarRel Eq view owners s loc old block argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Observations m pF target source ∧
      (FairDiverges (Step (installReaders programT pF pG)) (runtimePool target) →
        FairDiverges (Step (installReaders programS pF pG)) (runtimePool source)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.init_call_two_readers_adequacy
    related wfT wfS rootT rootS publicByte bounds readerF readerG zeroRel safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
