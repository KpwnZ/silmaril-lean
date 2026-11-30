module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Rank
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Rounds

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair

open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule physicalRank roundSchedule)

/-- An old unselected slot keeps its exact thread even across append steps. -/
theorem steps_other {program : OpenCall.Program} {p q : Pool} {is : List Nat} {j : Nat}
    (run : Finite.Steps program p is q) (old : j < p.threads.length) (omitted : j ∉ is) :
    q.threads[j]? = p.threads[j]? :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.steps_other
    run old omitted

/-- Match a finite actual prefix. An old slot omitted on the source has nonincreasing
rank, strictly decreasing if the target selected it. An empty source match cannot
grow the pool. -/
theorem match_ranked_steps {m : Model} {fs : List Footprint} {t s t' : Pool} {is : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t is t') :
    ∃ js fs' s', MatchesSchedule is js ∧ Finite.Steps m.sourceProgram s js s' ∧
      Policy m fs' ∧ Finite.Related m fs' t' s' ∧
      (js = [] → t'.threads.length = t.threads.length) ∧
      ∀ j, j < t.threads.length → j ∉ js → physicalRank t' j ≤ physicalRank t j ∧
        (j ∈ is → physicalRank t' j < physicalRank t j) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.match_ranked_steps
    programs policy related safe run

/-- A prefix that omits the pending parent keeps its fork certificate on both original
pools. -/
theorem pending_without_selection {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (omitted : j + 1 ∉ schedule) :
    ∃ matched s', MatchesSchedule schedule matched ∧ Finite.Steps m.sourceProgram s matched s' ∧
      Pending m fs j parent child pt ps ct cs t' s' ∧ j + 1 ∉ matched :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.pending_without_selection
    programs policy split pending safe run omitted

/-- Split an actual finite schedule at its first selection of the pending parent. The
source takes one fork at the corresponding point and matches the settled suffix. -/
theorem match_birth {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (selected : j + 1 ∈ schedule) :
    Nonempty (BirthRound m fs j parent child ct cs t s t' schedule) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.match_birth
    programs policy split pending safe run selected

/-- Concatenate the matched prefix, physical birth and matched suffix. -/
theorem BirthRound.source_match {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule) :
    MatchesSchedule schedule (round.sourceBefore ++ (j + 1) :: round.sourceAfter) ∧
      Finite.Steps m.sourceProgram s (round.sourceBefore ++ (j + 1) :: round.sourceAfter) round.lastS :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.source_match round

/-- At the start of the birth round the future child slot is absent on both sides. -/
theorem child_absent_at_start {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule) :
    t.threads[t.threads.length]? = none ∧ s.threads[t.threads.length]? = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.child_absent_at_start
    round

/-- The whole birth interval adds exactly one physical slot to each pool. -/
theorem birth_lengths {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule) :
    t'.threads.length = t.threads.length + 1 ∧ round.lastS.threads.length = s.threads.length + 1 :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.birth_lengths
    round

/-- If the child is not selected in the rest of the birth round, its actual appended
thread is still present at the next boundary on both sides. -/
theorem child_at_boundary {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule)
    (omittedT : t.threads.length ∉ round.after) :
    t'.threads[t.threads.length]? = some (asThread ct) ∧
      round.lastS.threads[t.threads.length]? = some (asThread cs) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.child_at_boundary
    round omittedT

/-- Reblock the actual round sequence for any checked ranked match on
the existing growing-pool primitive. -/
theorem match_rounds_for {tp sp : OpenCall.Program} {t s : Pool}
    (sim : RankedSimulation tp sp) (related : sim.related t s)
    (safe : Finite.Safe sp s) (target : Run tp t) (fair : target.Fair) :
    ∃ source : Run sp s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, sim.related (target.pool (index n)) (source.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.match_rounds_for
    sim related safe target fair

/-- Match a fair target run by grouping nonempty contiguous intervals of target rounds,
preserving physical indices and the current footprint policy at every source
boundary. -/
theorem match_rounds {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, ∃ footprints : Nat → List Footprint,
        index 0 = 0 ∧
        (∀ n, Policy m (footprints n) ∧ Finite.Related m (footprints n) (target.pool (index n)) (source.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.match_rounds
    programs policy related safe target fair

/-- Fair coverage at a pending start guarantees the finite birth split. -/
theorem match_birth_round {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (coverage : Covers t schedule) :
    Nonempty (BirthRound m fs j parent child ct cs t s t' schedule) :=
  match_birth programs policy split pending safe run (coverage (j + 1) ⟨_, pending.forkT⟩)

theorem match_fair_divergence {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (diverges : ∃ target : Run m.targetProgram t, target.Fair) :
    ∃ source : Run m.sourceProgram s, source.Fair := by
  obtain ⟨target, fair⟩ := diverges
  obtain ⟨source, fairSource, _⟩ := match_rounds programs policy related safe target fair
  exact ⟨source, fairSource⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair
