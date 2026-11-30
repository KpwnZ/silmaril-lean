module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Pending
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Simulation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite

open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank)
open Concurrent (PoolSteps)

theorem append {program : OpenCall.Program} {p q r : Pool} {a b : List Nat}
    (first : Steps program p a q) (rest : Steps program q b r) : Steps program p (a ++ b) r :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.append
    first rest

/-- Source safety at the original physical pool holds at the endpoint of any actual finite
prefix. -/
theorem reachable_safe {program : OpenCall.Program} {initial reached : Pool} {schedule : List Nat}
    (safe : Safe program initial) (reaches : Steps program initial schedule reached) : Safe program reached :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.reachable_safe
    safe reaches

theorem of_scheduled {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (run : PoolSteps (Scheduled.Step program) p schedule q) : Steps program p schedule q :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.of_scheduled
    run

theorem selected_lookup {program : OpenCall.Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (step : Step program p i spawned q) : ∃ e, p.threads[i]? = some (.inl e) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.selected_lookup step

/-- An enabled ordinary step excludes a fork at the same evaluation focus. -/
theorem empty_of_ready {program : OpenCall.Program} {p q : Pool} {i : Nat} {e : Source.Expr}
    {spawned : List Source.Expr} (found : p.threads[i]? = some (.inl e))
    (ready : Concurrent.Reducible (Scheduled.Step program) p.state e)
    (step : Step program p i spawned q) : spawned = [] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.empty_of_ready found ready step

/-- The continuation syntax excludes a spawn independently of the program table. -/
theorem empty_of_continuation {m : Model} {program : OpenCall.Program} {s q : Pool}
    {i : Nat} {e : Source.Expr} {spawned : List Source.Expr}
    (found : s.threads[i]? = some (.inl e)) (grammar : Scheduled.SourceContinuation m e)
    (edge : Step program s i spawned q) : spawned = [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.empty_of_continuation found grammar edge

/-- The admitted source continuation at the selected index excludes a spawn. -/
theorem empty_of_grammar {m : Model} {s q : Pool} {i : Nat} {e : Source.Expr}
    {spawned : List Source.Expr} (found : s.threads[i]? = some (.inl e))
    (grammar : Scheduled.SourceContinuation m e) (edge : Step m.sourceProgram s i spawned q) :
    spawned = [] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.empty_of_grammar found grammar edge

/-- An actual nonselected edge preserves the fork code, split and every unselected frame.
Its source match is replayed on the original physical pool. -/
theorem pending_step {m : Model} {fs : List Footprint} {j i : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {spawned : List Source.Expr}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Safe m.sourceProgram s)
    (apart : i ≠ j + 1) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ ∃ n s', Steps m.sourceProgram s (List.replicate n i) s' ∧
      Pending m fs j parent child pt ps ct cs t' s' ∧ KeepsOthers fs i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.pending_step
    programs policy split pending safe apart actual

/-- With the pending fork consumed, every actual edge stays in the same
ordinary relation and has an empty spawn list. -/
theorem match_settled_step {m : Model} {fs : List Footprint} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr}
    (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Aliases.Related m fs t s) (safe : Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ ∃ n s', Steps m.sourceProgram s (List.replicate n i) s' ∧
      Aliases.Related m fs t' s' ∧ (n = 0 → physicalRank t' i < physicalRank t i) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.match_settled_step
    programs policy related safe actual

/-- Each actual step matches at the same physical index. A birth takes one real source fork
and grows the current footprint policy. -/
theorem match_step {m : Model} {fs : List Footprint} {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs t s) (safe : Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' s', Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m fs' t' s' ∧ (n = 0 → physicalRank t' i < physicalRank t i) ∧
      ((spawned = [] ∧ fs' = fs) ∨
        (∃ childT childS, spawned = [childT] ∧ n = 1 ∧ fs'.length = fs.length + 1 ∧
          Step m.sourceProgram s i [childS] s')) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.match_step
    programs policy related safe actual

/-- Match any finite physical schedule, threading source safety and the current policy
through the actual endpoints. -/
theorem match_steps {m : Model} {fs : List Footprint} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs t s)
    (safe : Safe m.sourceProgram s) (run : Steps m.targetProgram t schedule t') :
    ∃ matched fs' s', MatchesSchedule schedule matched ∧
      Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.match_steps
    programs policy related safe run

/-- Observe any physical return at a related pair of endpoints. -/
theorem returns {m : Model} {fs : List Footprint} {t s : Pool} {i : Nat} {v : Source.Result}
    (programs : RelatedPrograms m) (related : Related m fs t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.returns
    programs related found

/-- Every reachable target pool is safe, and every returned slot has a matching observation,
including appended slots. -/
theorem adequacy {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs t s)
    (safe : Safe m.sourceProgram s) : Adequacy m t s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.adequacy
    programs policy related safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite
