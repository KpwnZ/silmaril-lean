module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Pending
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Replay

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Finite
open Example18.Entry.Interleaved.FinitePools.Aliases (progress_of_grammar match_step_of_grammar)
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank)

theorem progress {m : Model} {fs : List Footprint} {t s : Pool} {i : Nat} {e : Source.Expr}
    (programs : RelatedPrograms m) (related : Related m fs t s) (safe : Safe m.sourceProgram s)
    (found : t.threads[i]? = some (.inl e)) : ∃ spawned next, Step m.targetProgram t i spawned next := by
  cases related with
  | settled settled =>
    obtain ⟨_, _, edge⟩ := progress_of_grammar programs settled (scheduled_safe programs safe) found
    exact ⟨[], _, empty_step_iff.mpr (.run found edge)⟩
  | pending split pending => exact pending_progress programs split pending safe found

theorem match_settled_step {m : Model} {fs : List Footprint} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr}
    (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Example18.Entry.Interleaved.FinitePools.Aliases.Related m fs t s)
    (safe : Safe m.sourceProgram s) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ ∃ n s', Steps m.sourceProgram s (List.replicate n i) s' ∧
      Example18.Entry.Interleaved.FinitePools.Aliases.Related m fs t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) := by
  obtain ⟨_, found⟩ := selected_lookup actual
  have safeOrdinary := scheduled_safe programs safe
  have empty := empty_of_ready found (progress_of_grammar programs related safeOrdinary found) actual
  subst spawned
  obtain ⟨n, s', run, related', _, rank⟩ :=
    match_step_of_grammar programs policy related safeOrdinary (empty_step_iff.mp actual)
  exact ⟨rfl, n, s', of_scheduled run, related', rank⟩

theorem match_step {m : Model} {fs : List Footprint} {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs t s) (safe : Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' s', Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m fs' t' s' ∧ (n = 0 → physicalRank t' i < physicalRank t i) ∧
      ((spawned = [] ∧ fs' = fs) ∨
        (∃ childT childS, spawned = [childT] ∧ n = 1 ∧ fs'.length = fs.length + 1 ∧
          Step m.sourceProgram s i [childS] s')) := by
  cases related with
  | settled settled =>
    obtain ⟨empty, n, s', run, related', rank⟩ := match_settled_step programs policy settled safe actual
    exact ⟨n, fs, s', run, policy, .settled related', rank, .inl ⟨empty, rfl⟩⟩
  | @pending j parent child parentT parentS childT childS _ _ split pending =>
    by_cases selected : i = j + 1
    · subst i
      obtain ⟨one, policy', s', matched, related'⟩ := match_peer_fork policy split pending actual
      refine ⟨1, _, s', .cons matched.sourceStep .refl, policy', .settled related', nofun, .inr ?_⟩
      exact ⟨childT, childS, one, rfl, by simp [splitFootprints], matched.sourceStep⟩
    · obtain ⟨empty, n, s', run, pending', _, rank⟩ := pending_step programs policy split pending safe selected actual
      exact ⟨n, fs, s', run, policy, .pending split pending', rank, .inl ⟨empty, rfl⟩⟩

theorem match_steps {m : Model} {fs : List Footprint} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs t s)
    (safe : Safe m.sourceProgram s) (run : Steps m.targetProgram t schedule t') :
    ∃ matched fs' s', MatchesSchedule schedule matched ∧
      Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' t' s' := by
  induction run generalizing fs s with
  | refl => exact ⟨[], fs, s, .nil, .refl, policy, related⟩
  | cons edge _ ih =>
    obtain ⟨n, nextFs, nextS, first, nextPolicy, nextRelated, _, _⟩ :=
      match_step programs policy related safe edge
    obtain ⟨tail, lastFs, lastS, aligned, rest, lastPolicy, lastRelated⟩ :=
      ih nextPolicy nextRelated (reachable_safe safe first)
    exact ⟨_, lastFs, lastS, .cons n aligned, append first rest, lastPolicy, lastRelated⟩

theorem returns {m : Model} {fs : List Footprint} {t s : Pool} {i : Nat} {v : Source.Result}
    (programs : RelatedPrograms m) (related : Related m fs t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w := by
  cases related with
  | settled settled => exact Example18.Entry.Interleaved.FinitePools.Aliases.returns programs settled found
  | pending split pending => exact pending_returns programs split pending found

theorem adequacy {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs t s)
    (safe : Safe m.sourceProgram s) : Adequacy m t s := by
  constructor
  · intro _ _ run _ _ found
    obtain ⟨_, _, _, _, sourceRun, _, after⟩ := match_steps programs policy related safe run
    exact progress programs after (reachable_safe safe sourceRun) found
  · intro _ _ _ _ run found
    obtain ⟨matched, _, s', aligned, sourceRun, _, after⟩ := match_steps programs policy related safe run
    obtain ⟨w, foundS, observed⟩ := returns programs after found
    exact ⟨matched, s', w, aligned, sourceRun, foundS, observed⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite
