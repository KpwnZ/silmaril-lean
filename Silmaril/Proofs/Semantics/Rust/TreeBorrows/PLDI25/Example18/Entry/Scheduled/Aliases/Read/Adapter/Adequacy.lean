module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Ranked
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Tail

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (Model Slot runtimePool entryT entryS RelatedPrograms)
open Concurrent (PoolSafe)

private theorem reader_prefix {m : Model} {p : Sparse.Place} {t s : Sparse.State} (hand : Handoff m p t s) :
    Prefix (installReadF m.targetProgram p) 4 (entryT m t) (.inl m.restFT, t) ∧
    Prefix (installReadF m.sourceProgram p) 4 (entryS m s) (.inl m.restFS, s) := by
  obtain ⟨_, _, _, _, _, next⟩ := reader_ranked hand
  obtain ⟨t0, s0⟩ := next 0 (by decide)
  obtain ⟨t1, s1⟩ := next 1 (by decide)
  obtain ⟨t2, s2⟩ := next 2 (by decide)
  obtain ⟨t3, s3⟩ := next 3 (by decide)
  exact ⟨prefix_append t3 (prefix_append t2 (prefix_append t1 t0)),
    prefix_append s3 (prefix_append s2 (prefix_append s1 s0))⟩

private theorem singleton_index {a : Thread} {i : Nat} {e : Source.Expr}
    (lookup : [a][i]? = some (.inl e)) : i = 0 := by cases i <;> simp_all

private theorem prefix_safe {program : OpenCall.Program} {a b : Slot} {n : Nat}
    (pre : Prefix program n a b) (safe : PoolSafe (Step program) (runtimePool b)) :
    PoolSafe (Step program) (runtimePool a) := by
  induction pre with
  | done => exact safe
  | @advance _ e s next _ first unique _ ih =>
    intro schedule last run i expr lookup
    cases run with
    | refl =>
      have atZero := singleton_index lookup
      subst i
      cases lookup
      exact ⟨_, _, first⟩
    | cons chosen rest =>
      cases chosen with
      | run atSlot effect =>
        have atZero := singleton_index atSlot
        subst_vars
        have exprEq := Sum.inl.inj (Option.some.inj atSlot)
        subst_vars
        have eq := unique effect
        cases eq
        exact ih safe rest lookup

private theorem bodies_at_g {m : Model}
    (tables : Callee.ProgramRel m.targetProgram m.sourceProgram m.allowed m.scalarRel m.resultRel)
    (args : m.resultRel m.argGT m.argGS)
    (installed : ∃ fn, m.sourceProgram "g" = some fn) :
    (∀ fn, m.targetProgram "g" = some fn → Tail m.argGT (fn.apply m.argGT)) ∧
    (∀ fn, m.sourceProgram "g" = some fn → Tail m.argGS (fn.apply m.argGS)) := by
  obtain ⟨fnS, lookupS⟩ := installed
  obtain ⟨fnT, lookupT, bodies⟩ := tables "g" fnS lookupS
  have grammar := body_tail m.argGT m.argGS (bodies m.argGT m.argGS args)
  constructor
  · intro fn lookup
    rw [lookupT] at lookup
    cases lookup
    exact grammar.1
  · intro fn lookup
    rw [lookupS] at lookup
    cases lookup
    exact grammar.2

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
      Observations m p target source := by
  obtain ⟨block, atFT, atFS, runT, runS, framed, wfEntryT, cleanup, _, _, replayT, replayS,
    shapeT, shapeS, fresh, outsideT, outsideS⟩ :=
    Allocation.init_allocate_retag_with_aliases (programT := installReadF programT p)
      (programS := installReadF programS p) related wfT wfS rootT rootS publicByte bounds
      argFT argFS argGT argGS
  let m := model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have held : PhaseScheduler.Aliases.Reserved m atFT atFS :=
    ⟨⟨framed, fun q permit => public_store_after_entry wfT wfS fresh outsideT outsideS
      (otherBlocks q permit) (writes q permit)⟩, wfEntryT, rfl, cleanup, shapeT, shapeS⟩
  have hand : Handoff m p atFT atFS :=
    ⟨held, public_store_after_entry wfT wfS fresh outsideT outsideS readerOutside reader⟩
  obtain ⟨readT, readS⟩ := reader_prefix hand
  have prefixT : Prefix (installReadF programT p) 16 (initial t loc old argFT argGT true) (.inl m.restFT, atFT) :=
    prefix_append (of_steps runT rfl) readT
  have prefixS : Prefix (installReadF programS p) 16 (initial s loc old argFS argGS false) (.inl m.restFS, atFS) :=
    prefix_append (of_steps runS rfl) readS
  obtain ⟨bodyT, bodyS⟩ := bodies_at_g (m := m) tables argsG installedG
  have tailT : Tail m.argGT m.restFT := afterF_tail _ _ _ _
  have tailS : Tail m.argGS m.restFS := afterF_tail _ _ _ _
  have handoffSafe : PoolSafe (Activation.Step programS) (runtimePool (.inl m.restFS, atFS)) :=
    (tail_safe_iff (p := p) bodyS tailS).mp
      (by intro _ _ run _ _ lookup; exact safe (Adequacy.append_steps (Adequacy.prefix_run prefixS) run) lookup)
  -- The scheduler starts beyond f. Its unused f argument fields can use the
  -- already related g arguments; no relation on the original f arguments is needed.
  let post := { m with argFT := m.argGT, argFS := m.argGS }
  have programs : RelatedPrograms post := ⟨tables, argsG, argsG, otherBlocks, zeroRel⟩
  have phase : PhaseScheduler.Aliases.Phase post (.inl m.restFT, atFT) (.inl m.restFS, atFS) :=
    .copy ⟨held.world, held.targetWF, held.size, held.cleanup, held.targetTree, held.sourceTree⟩
  obtain ⟨_, returns, targetSafe⟩ := PhaseScheduler.Aliases.scheduler_adequacy programs phase handoffSafe
  refine ⟨block, atFT, atFS, prefixT, prefixS, replayT, replayS, hand, handoffSafe, ⟨?_, ?_⟩⟩
  · exact prefix_safe prefixT ((tail_safe_iff (p := p) bodyT tailT).mpr targetSafe)
  · intro schedule last value run returned
    obtain ⟨_, _, after⟩ := Adequacy.prefix_return prefixT run returned
    obtain ⟨_, sourceLast, sourceRun, sourceReturned, obs⟩ :=
      returns ((tail_runs_iff (p := p) bodyT tailT).mp after) returned
    exact ⟨_, sourceLast, Adequacy.append_steps (Adequacy.prefix_run prefixS)
      ((tail_runs_iff (p := p) bodyS tailS).mpr sourceRun), sourceReturned, obs.1, obs.2.1,
      ⟨obs.2.2.related, obs.2.2.publicByte, obs.2.2.targetEnded, obs.2.2.sourceEnded⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
