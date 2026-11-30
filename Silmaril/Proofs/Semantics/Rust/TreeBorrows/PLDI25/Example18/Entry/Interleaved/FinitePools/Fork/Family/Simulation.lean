module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Mask

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule physicalRank)

theorem ranked_match_step {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {i : Nat}
    {spawned : List Source.Expr} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → spawned = [] ∧ physicalRank t' i < physicalRank t i) ∧
      (spawned ≠ [] → n = 1 ∧ remaining plans' + 1 = remaining plans) ∧
      ∀ {j plan}, plans'[j]? = some (some plan) →
        plans[j]? = some (some plan) ∧ j + 1 ≠ i := by
  cases marked : pendingAt plans i with
  | none =>
    obtain ⟨empty, length, n, s', steps, related', rank⟩ := ordinary_step programs policy related safe marked actual
    refine ⟨n, fs, plans, s', steps, policy, related', congrArg (· + remaining plans) length,
      fun zero => ⟨empty, rank zero⟩, fun nonempty => (nonempty empty).elim, ?_⟩
    intro j plan found
    refine ⟨found, ?_⟩
    intro selected
    have visible := at_pending_iff.mpr found
    rw [selected, marked] at visible
    cases visible
  | some plan =>
    cases i with
    | zero => cases marked
    | succ j =>
      have atPlan := at_pending_iff.mp marked
      obtain ⟨_, policy', s', birth, related'⟩ := match_birth policy related atPlan actual
      have used := consume_count atPlan
      refine ⟨1, _, consume plans j, s', .cons birth.sourceStep .refl, policy', related', ?_,
        nofun, fun _ => ⟨rfl, used⟩, ?_⟩
      · rw [birth.lengths.1]
        omega
      · intro k other found
        obtain ⟨different, previous⟩ := consume_pending_other found
        exact ⟨previous, fun eq => different (Nat.succ.inj eq)⟩


theorem match_step {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {i : Nat}
    {spawned : List Source.Expr} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans := by
  obtain ⟨n, fs', plans', s', run, policy', related', count, _, _, _⟩ :=
    ranked_match_step programs policy related safe actual
  exact ⟨n, fs', plans', s', run, policy', related', count⟩

theorem match_steps_retaining {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      ∀ {j plan}, plans'[j]? = some (some plan) →
        plans[j]? = some (some plan) ∧ j + 1 ∉ schedule := by
  induction run generalizing fs plans s with
  | refl => exact ⟨[], fs, plans, s, .nil, .refl, policy, related, rfl, fun found => ⟨found, by simp⟩⟩
  | cons edge _ ih =>
    obtain ⟨n, fs₁, plans₁, s₁, first, policy₁, related₁, used₁, _, _, kept₁⟩ :=
      ranked_match_step programs policy related safe edge
    obtain ⟨tail, fs', plans', s', aligned, rest, policy', after, used₂, kept₂⟩ :=
      ih policy₁ related₁ (Finite.reachable_safe safe first)
    refine ⟨_, fs', plans', s', .cons n aligned, Finite.append first rest, policy', after, used₂.trans used₁, ?_⟩
    intro j plan found
    obtain ⟨mid, omitted⟩ := kept₂ found
    obtain ⟨initial, other⟩ := kept₁ mid
    exact ⟨initial, fun mem => (List.mem_cons.mp mem).elim other omitted⟩

theorem match_steps {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans := by
  obtain ⟨js, fs', plans', s', aligned, steps, policy', related', count, _⟩ :=
    match_steps_retaining programs policy related safe run
  exact ⟨js, fs', plans', s', aligned, steps, policy', related', count⟩

theorem adequacy {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) : Finite.Adequacy m t s := by
  constructor
  · intro _ _ run _ _ found
    obtain ⟨_, _, _, _, _, sourceRun, _, after, _⟩ := match_steps programs policy related safe run
    exact progress programs after (Finite.reachable_safe safe sourceRun) found
  · intro _ _ _ _ run found
    obtain ⟨matched, _, _, s', aligned, sourceRun, _, after, _⟩ := match_steps programs policy related safe run
    obtain ⟨w, foundS, obs⟩ := returns programs after found
    exact ⟨matched, s', w, aligned, sourceRun, foundS, obs⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
