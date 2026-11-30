module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Ranked
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Tail
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read

open PhaseScheduler (Model runtimePool)
open Concurrent (PoolSafe PoolSteps)

/-- One checked reader reduction. The rank drops by one, and the Prefix certificate
inverts every combined-runtime step at this redex. -/
theorem reader_step {program : OpenCall.Program} {s : Sparse.State}
    {p : Sparse.Place} {value : Sparse.Scalar} {arg : Source.Result} {rest : Source.Expr} {n : Nat}
    (rank : n < 4) (running : rest.toResult = none)
    (size : p.size = 1) (heap : s.heap p.location = some value)
    (access : s.blocks.read s.calls p = some s.blocks) :
    Prefix (installReadF program p) 1 (.inl (readerExpr p arg rest value (n + 1)), s)
      (.inl (readerExpr p arg rest value n), s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.reader_step rank running size heap access

/-- Every actual reader step has exactly one source step at the corresponding rank.
The related public bytes supply the values, with the full Reserved world at every rank. -/
theorem reader_ranked {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    (hand : Handoff m p t s) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ m.scalarRel vt vs ∧
      ∀ n, n < 4 →
        Prefix (installReadF m.targetProgram p) 1
          (.inl (readerExpr p m.argFT m.restFT vt (n + 1)), t)
          (.inl (readerExpr p m.argFT m.restFT vt n), t) ∧
        Prefix (installReadF m.sourceProgram p) 1
          (.inl (readerExpr p m.argFS m.restFS vs (n + 1)), s)
          (.inl (readerExpr p m.argFS m.restFS vs n), s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.reader_ranked hand

/-- After the reader, the installed runtime and base Activation runtime have
exactly the same finite schedules, thread results and physical states. -/
theorem tail_runs_iff {program : OpenCall.Program} {p : Sparse.Place} {argG : Source.Result}
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s : Sparse.State} (input : Tail argG e)
    {last : Pool} {schedule : List Nat} :
    PoolSteps (Step (installReadF program p)) (runtimePool (.inl e, s)) schedule last ↔
      PoolSteps (Activation.Step program) (runtimePool (.inl e, s)) schedule last :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.tail_runs_iff body input

/-- Safety of the post-reader continuation transfers in both directions,
including reducibility at every reachable running slot. -/
theorem tail_safe_iff {program : OpenCall.Program} {p : Sparse.Place} {argG : Source.Result}
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s : Sparse.State} (input : Tail argG e) :
    PoolSafe (Step (installReadF program p)) (runtimePool (.inl e, s)) ↔
      PoolSafe (Activation.Step program) (runtimePool (.inl e, s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.tail_safe_iff body input

/-- The literal singleton InitCall pools execute twelve entry steps and the four
reader reductions. The retained alias tree and Reserved world supply the
activation handoff. Source safety at literal entry yields target safety and
a source match for every return through the checked suffix. -/
theorem init_call_read_refines {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {p : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (reader : Callee.PublicStore view owners loc t s p) (readerOutside : p.location.1 ≠ loc.1)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (installedG : ∃ fn, programS "g" = some fn) (argsG : resultRel argGT argGS)
    (writes : ∀ q, allowed q → Callee.PublicStore view owners loc t s q)
    (otherBlocks : ∀ q, allowed q → q.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step (installReadF programS p)) (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix (installReadF programT p) 16 target (.inl m.restFT, atFT) ∧
      Prefix (installReadF programS p) 16 source (.inl m.restFS, atFS) ∧
      RetagReplay t atFT loc old m.via m.call ∧ RetagReplay s atFS loc old m.via m.call ∧
      Handoff m p atFT atFS ∧
      PoolSafe (Activation.Step programS) (runtimePool (.inl m.restFS, atFS)) ∧
      Observations m p target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.init_call_read_refines
    related wfT wfS rootT rootS publicByte bounds reader readerOutside tables installedG argsG writes otherBlocks zeroRel safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
