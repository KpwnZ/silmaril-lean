module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryMain
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryPeers
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryTables

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans pendingAt consume remaining)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank roundSchedule)

theorem ranked_match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  cases i with
  | zero =>
    obtain ⟨empty, length, n, s', run, next, rank, _⟩ := match_caller programs policy rel safe actual
    exact ⟨n, fs, plans, s', run, policy, next, congrArg (· + remaining plans) length, fun h => ⟨rfl, empty, rank h⟩⟩
  | succ j =>
    cases marked : pendingAt plans (j + 1) with
    | none =>
      obtain ⟨_, length, s', edge, next, _⟩ := match_peer programs policy rel marked actual
      exact ⟨1, fs, plans, s', .cons edge .refl, policy, next, congrArg (· + remaining plans) length, nofun⟩
    | some plan =>
      have atPlan := Family.at_pending_iff.mp marked
      obtain ⟨_, policy', s', birth, next⟩ :=
        match_birthWith (sp := (installed m site).sourceProgram) policy rel atPlan actual
      refine ⟨1, _, consume plans j, s', .cons birth.sourceStep .refl, policy', next, ?_, nofun⟩
      have spent := Family.consume_count atPlan
      rw [birth.lengths.1]
      omega

theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (run : Finite.Steps (installed m site).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram s matched s' ∧ Policy m fs' ∧ Related m site fs' plans' t' s' := by
  induction run generalizing fs plans s with
  | refl => exact ⟨[], fs, plans, s, .nil, .refl, policy, rel⟩
  | cons head _ ih =>
    obtain ⟨n, _, _, _, first, policy', rel', _, _⟩ := ranked_match_step programs policy rel safe head
    obtain ⟨_, fs', plans', s', aligned, rest, finalPolicy, after⟩ := ih policy' rel' (Finite.reachable_safe safe first)
    exact ⟨_, fs', plans', s', .cons n aligned, Finite.append first rest, finalPolicy, after⟩

private theorem progress {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (programs : Programs m site) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step (installed m site).targetProgram t i spawned next := by
  cases i with
  | zero =>
    obtain ⟨_, _, edge⟩ := caller_ready programs rel safe found
    exact ⟨[], _, empty_step_iff.mpr (.run found (install_step programs.targetFree edge))⟩
  | succ j =>
    cases visible : pendingAt plans (j + 1) with
    | none =>
      obtain ⟨_, _, edge⟩ := peer_ready programs rel visible found
      exact ⟨[], _, empty_step_iff.mpr (.run found edge)⟩
    | some plan =>
      have atPlan := Family.at_pending_iff.mp visible
      have apart : j + 1 ≠ site.peer + 1 := by
        intro eq
        have same := Nat.succ.inj eq
        rw [same, rel.loopOrdinary] at atPlan
        cases atPlan
      exact ⟨_, _, fork_selected ((park_other site t apart).symm.trans (rel.family.atPending atPlan).target)⟩

theorem returns {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {i : Nat} {v : Source.Result} (programs : Programs m site) (rel : Related m site fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes (installed m site) i t v s w := by
  have apart : i ≠ site.peer + 1 := by
    rintro rfl
    obtain ⟨_, _, loopT, _, _⟩ := cycle_at rel.loop
    rw [found] at loopT
    cases loopT
  obtain ⟨w, atSource, obs⟩ := Family.returns programs.caller rel.family ((park_other site t apart).trans found)
  exact ⟨w, (park_other site s apart).symm.trans atSource, obs.1, obs.2.1, fun h => by
    obtain ⟨related, byte, targetEnded, sourceEnded⟩ := obs.2.2 h
    exact ⟨related, byte, targetEnded, sourceEnded⟩⟩

theorem adequacy {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Finite.Adequacy (installed m site) t s := by
  constructor
  · intro _ _ run _ _ found
    obtain ⟨_, _, _, _, _, sourceRun, _, after⟩ := match_steps programs policy rel safe run
    exact progress programs after (Finite.reachable_safe safe sourceRun) found
  · intro _ _ _ _ run found
    obtain ⟨matched, _, _, s', aligned, sourceRun, _, after⟩ := match_steps programs policy rel safe run
    obtain ⟨w, foundS, obs⟩ := returns programs after found
    exact ⟨matched, s', w, aligned, sourceRun, foundS, obs⟩

private theorem source_active {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool} {i : Nat}
    (programs : Programs m site) (rel : Related m site fs plans t s) (live : activeAt s i) : activeAt t i := by
  obtain ⟨e, atSource⟩ := live
  have lengths := parked_family_lengths rel.family
  have inTarget : i < t.threads.length := by
    have inSource := (List.getElem?_eq_some_iff.mp atSource).1
    omega
  have atTarget : t.threads[i]? = some t.threads[i] := List.getElem?_eq_some_iff.mpr ⟨inTarget, rfl⟩
  generalize t.threads[i] = thread at atTarget
  cases thread with
  | inl e => exact ⟨e, atTarget⟩
  | inr v =>
    obtain ⟨_, done, _⟩ := returns programs rel atTarget
    rw [atSource] at done
    cases done

theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (target : Fair.Run (installed m site).targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run (installed m site).sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  let sim : Fair.RankedSimulation (installed m site).targetProgram (installed m site).sourceProgram := {
    related := fun t' s' => ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans
    active := by
      rintro _ _ _ ⟨_, _, _, after, _⟩ live
      exact source_active programs after live
    step := by
      rintro _ _ _ _ _ ⟨_, _, policy', after, budget⟩ actualSafe actual
      obtain ⟨n, fs', plans', s', edge, nextPolicy, next, kept, rank⟩ :=
        ranked_match_step programs policy' after actualSafe actual
      exact ⟨n, s', edge, ⟨fs', plans', nextPolicy, next, kept.trans budget⟩,
        fun zero => (rank zero).2⟩ }
  exact Fair.match_rounds_for sim ⟨fs, plans, policy, rel, rfl⟩ safe target fair

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
