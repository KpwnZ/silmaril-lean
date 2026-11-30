module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans pendingAt remaining consume)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

theorem match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (tables : Tables m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (actual : Step m.targetProgram t i spawned t') :
    ∃ fs' plans' s', Finite.Steps m.sourceProgram s [i] s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans := by
  cases marked : pendingAt plans i with
  | none =>
    obtain ⟨_, length, s', edge, after, _⟩ := match_ordinary tables policy rel marked actual
    exact ⟨fs, plans, s', .cons edge .refl, policy, after, congrArg (· + remaining plans) length⟩
  | some plan =>
    cases i with
    | zero => cases marked
    | succ j =>
      have atPlan := Family.at_pending_iff.mp marked
      obtain ⟨_, policy', s', born, after⟩ := match_birth policy rel atPlan actual
      refine ⟨_, consume plans j, s', .cons born.sourceStep .refl, policy', after, ?_⟩
      have spent := Family.consume_count atPlan
      rw [born.lengths.1]
      omega

theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (tables : Tables m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ fs' plans' s', Finite.Steps m.sourceProgram s schedule s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans := by
  induction run generalizing fs plans s with
  | refl => exact ⟨fs, plans, s, .refl, policy, rel, rfl⟩
  | cons head _ ih =>
    obtain ⟨_, _, _, first, policy', rel', budget⟩ := match_step tables policy rel head
    obtain ⟨fs', plans', s', rest, finalPolicy, after, bound⟩ := ih policy' rel'
    exact ⟨fs', plans', s', Finite.append first rest, finalPolicy, after, bound.trans budget⟩

private theorem progress {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (tables : Tables m site) (rel : Related m site fs plans t s)
    (found : t.threads[i]? = some (.inl e)) : ∃ spawned next, Step m.targetProgram t i spawned next := by
  cases marked : pendingAt plans i with
  | none =>
    obtain ⟨_, _, edge⟩ := ordinary_progress tables rel marked found
    exact ⟨[], _, empty_step_iff.mpr (.run found edge)⟩
  | some plan =>
    cases i with
    | zero => cases marked
    | succ j =>
      have atPlan := Family.at_pending_iff.mp marked
      have notLoop : j + 1 ≠ site.peer + 1 := by
        intro eq
        have index := Nat.succ.inj eq
        rw [index, rel.loopOrdinary] at atPlan
        cases atPlan
      exact ⟨_, _, fork_selected ((park_other site t notLoop).symm.trans (rel.family.atPending atPlan).target)⟩

theorem target_safe {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s) :
    Finite.Safe m.targetProgram t := by
  intro _ _ run _ _ found
  obtain ⟨_, _, _, _, _, after, _⟩ := match_steps tables policy rel run
  exact progress tables after found

private theorem source_active {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {i : Nat} (rel : Related m site fs plans t s) (live : activeAt s i) : activeAt t i := by
  obtain ⟨e, found⟩ := live
  cases i with
  | zero =>
    rw [rel.mainS] at found
    cases found
  | succ j =>
    by_cases loop : j = site.peer
    · subst j
      have cycle := rel.loop
      rw [found] at cycle
      generalize eq : t.threads[site.peer + 1]? = thread at cycle
      cases cycle <;> exact ⟨_, eq⟩
    · have apart : j + 1 ≠ site.peer + 1 := fun eq => loop (Nat.succ.inj eq)
      cases visible : pendingAt plans (j + 1) with
      | some plan =>
        exact ⟨_, (park_other site t apart).symm.trans
          (rel.family.atPending (Family.at_pending_iff.mp visible)).target⟩
      | none =>
        have bound := (List.getElem?_eq_some_iff.mp found).1
        rw [(pool_lengths rel).2] at bound
        have atPlace : ∃ f, fs[j]? = some f := ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
        obtain ⟨_, atPlace⟩ := atPlace
        obtain ⟨_, _, _, _, frames, _⟩ := rel.family.framed
        obtain ⟨a, b, atT, atS, paired, _, _⟩ := frames.atPeer atPlace
        have liveS := (Family.mask_visible _ visible).trans ((park_other _ _ apart).trans found)
        cases Option.some.inj (atS.symm.trans liveS)
        cases a with
        | inl eT => exact ⟨eT, (park_other _ _ apart).symm.trans ((Family.mask_visible _ visible).symm.trans atT)⟩
        | inr =>
          obtain ⟨_, impossible⟩ := finite_machine.returned paired
          cases impossible

theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Fair.Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  let sim : Fair.RankedSimulation m.targetProgram m.sourceProgram := {
    related := fun t' s' => ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans
    active := by
      rintro _ _ _ ⟨_, _, _, after, _⟩ live
      exact source_active after live
    step := by
      rintro _ _ _ _ _ ⟨_, _, policy', after, budget⟩ _ actual
      obtain ⟨fs', plans', s', edge, nextPolicy, next, kept⟩ := match_step tables policy' after actual
      exact ⟨1, s', edge, ⟨fs', plans', nextPolicy, next, kept.trans budget⟩, nofun⟩ }
  exact Fair.match_rounds_for sim ⟨fs, plans, policy, rel, rfl⟩ safe target fair

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
