module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Fair

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)
open Fork.Fair (Covers Run)

/-- Reblock any actual fair target run as fair physical source rounds.
The initial certificate count bounds growth at every matched boundary.
The first covering target round selects all initially pending parents,
so every positive source boundary has exhausted the certificates. -/
theorem match_rounds {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, ∃ footprints : Nat → List Footprint, ∃ pending : Nat → Plans,
        index 0 = 0 ∧
        (∀ n, Policy m (footprints n) ∧
          Related m (footprints n) (pending n) (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining (pending n) = t.threads.length + remaining plans) ∧
        (∀ n, remaining (pending (n + 1)) = 0) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.match_rounds programs policy related safe target fair

/-- Every initially pending parent is already active. A covering round
therefore spends the whole current family at its actual selected indices. -/
theorem match_covering_round {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (coverage : Covers t schedule) :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' plans' t' s' ∧
      remaining plans' = 0 ∧ t'.threads.length = t.threads.length + remaining plans :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.match_covering_round programs policy related safe run coverage

/-- A live slot skipped through the end of a round, including a child
already appended in that round, is owed a selection at the next boundary. -/
theorem owed_after_omission {program : OpenCall.Program} {p q : Pool} {suffix next : List Nat}
    {i : Nat} {e : Source.Expr} (run : Finite.Steps program p suffix q)
    (found : p.threads[i]? = some (.inl e)) (omitted : i ∉ suffix) (coverage : Covers q next) :
    i ∈ next :=
  coverage i ⟨e, (Fork.Fair.steps_other run (List.getElem?_eq_some_iff.mp found).1 omitted).trans found⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
