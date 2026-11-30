module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Ranked
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Tail
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Active

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read

open PhaseScheduler (Active Model runtimePool)
open Concurrent (PoolSafe PoolSteps)

/-- Check one dispatch, copy, binding or discard in the combined runtime.
At each positive rank the certificate inverts every actual step. -/
theorem named_reader_step {program : OpenCall.Program} {s : Sparse.State}
    {name : String} {p : Sparse.Place} {value : Sparse.Scalar} {arg : Source.Result} {rest : Source.Expr} {n : Nat}
    (installed : program name = some (Callee.Read.fn p)) (rank : n < 4) (running : rest.toResult = none)
    (size : p.size = 1) (heap : s.heap p.location = some value)
    (access : s.blocks.read s.calls p = some s.blocks) :
    Prefix program 1 (.inl (namedReaderExpr name p arg rest value (n + 1)), s)
      (.inl (namedReaderExpr name p arg rest value n), s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.named_reader_step
    installed rank running size heap access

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
/-- At the literal g call after activation, derive both loaded scalars from a
certified separate public byte. Every target step has the corresponding
source step at the next lower rank. The exact successor states preserve the
Active permission, caller protectors and private local cell. -/
theorem active_reader_ranked {m : Model} {programT programS : OpenCall.Program} {p : Sparse.Place}
    {t s : Sparse.State} (active : Active m t s)
    (site : PublicRead m.activeView m.owners m.loc t s p)
    (installedT : programT "g" = some (Callee.Read.fn p))
    (installedS : programS "g" = some (Callee.Read.fn p)) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ m.scalarRel vt vs ∧
      ∀ n, n < 4 →
        Prefix programT 1 (.inl (namedReaderExpr "g" p m.argGT m.restGT vt (n + 1)), t)
          (.inl (namedReaderExpr "g" p m.argGT m.restGT vt n), t) ∧
        Prefix programS 1 (.inl (namedReaderExpr "g" p m.argGS m.restGS vs (n + 1)), s)
          (.inl (namedReaderExpr "g" p m.argGS m.restGS vs n), s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.active_reader_ranked
    active site installedT installedS

/-- The literal aliased InitCall with one separately certified reader at each
call reaches the post-g continuation after 24 selections. Source safety at
entry gives target safety and a source match for every target return,
including cleanup, publication and call exit. -/
theorem init_call_two_readers {programT programS : OpenCall.Program}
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
    ∃ block atFT atFS,
      let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
        scalarRel Eq view owners s loc old block argFT argFS argGT argGS
      let activeT := Activation.activatedCousinState atFT loc old m.via 0
      let activeS := Activation.activatedCousinState atFS loc old m.via 10
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix (installReaders programT pF pG) 24 target (.inl m.restGT, activeT) ∧
      PoolSteps (Step (installReaders programS pF pG)) (runtimePool source) (List.replicate 24 0)
        (runtimePool (.inl m.restGS, activeS)) ∧
      RetagReplay t atFT loc old m.via m.call ∧ RetagReplay s atFS loc old m.via m.call ∧
      Active m activeT activeS ∧ Observations m pF target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.init_call_two_readers
    related wfT wfS rootT rootS publicByte bounds readerF readerG zeroRel safe


end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
