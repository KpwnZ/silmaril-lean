module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryReplay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryTables

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans pendingAt mask)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
open Concurrent (PoolStep Reducible)
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (physicalRank)

/-- The ordinary matcher has already checked the shared state and peer
permits. Transport the pending physical fork code at untouched indices. -/
theorem after_ordinary {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' s' : Pool}
    {i n : Nat} (rel : Related m site fs plans t s) (visible : pendingAt plans i = none)
    (framed : Aliases.Related m fs (mask plans (park site t')) (mask plans (park site s')))
    (cycle : Cycling site t'.threads[site.peer + 1]? s'.threads[site.peer + 1]?)
    (target : Step (installed m site).targetProgram t i [] t')
    (source : Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s') :
    Related m site fs plans t' s' := by
  refine ⟨⟨rel.family.length, framed, ?_⟩, rel.loopPlace, rel.loopOrdinary, cycle⟩
  intro j plan atPlan
  have notSelected : j + 1 ≠ i := by
    intro eq
    have marked := Family.at_pending_iff.mpr atPlan
    rw [eq, visible] at marked
    cases marked
  have notLoop : j + 1 ≠ site.peer + 1 := by
    intro eq
    have peers := Nat.succ.inj eq
    rw [peers, rel.loopOrdinary] at atPlan
    cases atPlan
  have cert := rel.family.atPending atPlan
  have atT := (park_other site t notLoop).symm.trans cert.target
  have atS := (park_other site s notLoop).symm.trans cert.source
  have keepT := Fair.steps_other (.cons target .refl) (List.getElem?_eq_some_iff.mp atT).1
    (by simpa using notSelected)
  have keepS := Fair.steps_other source (List.getElem?_eq_some_iff.mp atS).1
    (fun member => notSelected (List.eq_of_mem_replicate member))
  exact {cert with
    target := (park_other site t' notLoop).trans (keepT.trans atT)
    source := (park_other site s' notLoop).trans (keepS.trans atS)}

theorem caller_ready_framed {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {e : Source.Expr} (programs : Programs m site)
    (framed : Aliases.Related m fs (mask plans (park site t)) (mask plans (park site s))) (safe : Finite.Safe (installed m site).sourceProgram s)
    (found : t.threads[0]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) t.state e :=
  Aliases.progress_of_grammar (t := mask plans (park site t)) (s := mask plans (park site s)) (i := 0)
    programs.caller framed (view_safe programs safe)
    ((ordinary_lookup (site := site) (plans := plans) rfl (Nat.zero_ne_add_one _)).trans found)

theorem caller_ready {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {e : Source.Expr} (programs : Programs m site)
    (rel : Related m site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (found : t.threads[0]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) t.state e :=
  caller_ready_framed programs rel.family.framed safe found

theorem match_caller_framed {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (before : Aliases.Related m fs (mask plans (park site t)) (mask plans (park site s)))
    (loop : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t 0 spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (installed m site).sourceProgram s (List.replicate n 0) s' ∧
        Aliases.Related m fs (mask plans (park site t')) (mask plans (park site s')) ∧
        Cycling site t'.threads[site.peer + 1]? s'.threads[site.peer + 1]? ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state := by
  obtain ⟨e, found⟩ := Finite.selected_lookup actual
  have ready := caller_ready_framed programs before safe found
  have installedReady : Reducible (Scheduled.Step (installed m site).targetProgram) t.state e := by
    obtain ⟨_, _, old⟩ := ready
    exact ⟨_, _, install_step programs.targetFree old⟩
  have noFork := Finite.empty_of_ready found installedReady actual
  subst spawned
  cases empty_step_iff.mp actual with
  | @run e' next state atSelect step =>
    cases Option.some.inj (found.symm.trans atSelect)
    have apart : 0 ≠ site.peer + 1 := Nat.zero_ne_add_one _
    have shadowFound := (ordinary_lookup (site := site) (plans := plans) rfl apart).trans found
    have baseline := remove_step_of_ready programs.targetFree ready step
    have shadowEdge : PoolStep (Scheduled.Step m.targetProgram) (mask plans (park site t)) 0
        (mask plans (park site (t.replace 0 next state))) :=
      (ordinary_replace _ rfl apart _ _).symm ▸ .run shadowFound baseline
    obtain ⟨n, _, sourceRun, framed, kept, rank⟩ := Aliases.match_step_of_grammar
      programs.caller policy before (view_safe programs safe) shadowEdge
    obtain ⟨s', physical, rfl⟩ := replay programs.sourceFree sourceRun
    obtain ⟨eT, eS, loopT, loopS, _⟩ := cycle_at loop
    have afterT := Fair.steps_other (.cons actual .refl) (List.getElem?_eq_some_iff.mp loopT).1
      (by simp)
    have afterS := Fair.steps_other physical (List.getElem?_eq_some_iff.mp loopS).1
      (fun member => Nat.succ_ne_zero _ (List.eq_of_mem_replicate member))
    refine ⟨rfl, List.length_set, n, s', physical, framed, by rwa [afterT, afterS], ?_, fun {_ _} atPlace {_} member =>
      kept.2 atPlace (Nat.succ_ne_zero _) member⟩
    simpa only [physicalRank, ordinary_lookup (site := site) (plans := plans) rfl apart] using rank

theorem match_caller {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t 0 spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (installed m site).sourceProgram s (List.replicate n 0) s' ∧
        Related m site fs plans t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state := by
  obtain ⟨empty, length, n, s', run, framed, cycle, rank, keeps⟩ :=
    match_caller_framed programs policy rel.family.framed rel.loop safe actual
  subst spawned
  exact ⟨rfl, length, n, s', run, after_ordinary rel rfl framed cycle actual run, rank, keeps⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
