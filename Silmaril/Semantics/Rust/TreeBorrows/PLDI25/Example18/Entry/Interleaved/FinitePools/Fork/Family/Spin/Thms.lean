module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Simulation
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryInit
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryReplay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryMain
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryPeers
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntrySimulation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule physicalRank)
open Family (Plans Plan Birth pendingAt remaining consume)

/-- Match an ordinary selection at the same physical index, preserving all unselected frames and pending fork certificates. -/
theorem match_ordinary {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (visible : pendingAt plans i = none) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step m.sourceProgram s i [] s' ∧ Related m site fs plans t' s' ∧ KeepsOthers fs i t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_ordinary
    tables policy rel visible actual

/-- Match a certified birth by one real source fork, retaining the loop slot and its frame. -/
theorem match_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (related : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth m.sourceProgram (j + 1) plan t s t' s' ∧
        Related m site (splitFootprints fs j plan.parent plan.child) (consume plans j) t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_birth
    policy related atPlan actual

/-- Every actual selection consumes exactly one source selection at its physical index. -/
theorem match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (tables : Tables m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (actual : Step m.targetProgram t i spawned t') :
    ∃ fs' plans' s', Finite.Steps m.sourceProgram s [i] s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_step
    tables policy rel actual

/-- Replay the exact physical schedule, including births and recursive peer reductions. -/
theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (tables : Tables m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ fs' plans' s', Finite.Steps m.sourceProgram s schedule s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_steps
    tables policy rel run

/-- Each live slot in every reachable target pool is enabled by its current certificate. -/
theorem target_safe {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s) :
    Finite.Safe m.targetProgram t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.target_safe
    tables policy rel

/-- Use the existing ranked round matcher with actual reachable source safety on the growing pool. -/
theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Fair.Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_rounds
    tables policy rel safe target fair

namespace Entry

open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Concurrent (PoolSafe)
open PhaseScheduler (runtimePool)
open Family (mask)

/-- Derive the combined relation at literal aliased InitCall using the existing fresh allocation and retag certificates. -/
theorem literal_related {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {site : Site} {footprints : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (targetFree : programT "spin" = none) (sourceFree : programS "spin" = none)
    (values : scalarRel site.targetValue site.sourceValue)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (peers : InitialPeers scalarRel site footprints plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left → footprints[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m site ∧ Related m site footprints plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.literal_related
    related wfT wfS rootT rootS publicByte bound tables targetFree sourceFree values argsF argsG
    writes otherBlocks zeroRel peers publicPeers pairwise

/-- Replay caller schedules on the physical source pool to obtain singleton post-entry safety. -/
theorem caller_safe {m : Model} {site : Site} {plans : Plans} {s : Pool}
    {thread : Thread} (programs : Programs m site)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (grammar : SourceGrammar m (mask plans (park site s)))
    (found : s.threads[0]? = some thread) :
    PoolSafe (Activation.Step m.sourceProgram) (runtimePool (thread, s.state)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.caller_safe
    programs safe grammar found

/-- Match an actual caller step while preserving every peer byte and tree. -/
theorem match_caller {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t 0 spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (installed m site).sourceProgram s (List.replicate n 0) s' ∧
        Related m site fs plans t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.match_caller
    programs policy rel safe actual

/-- Match a finite or looping peer at its physical slot, retaining the aliased caller and all pending certificates. -/
theorem match_peer {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (visible : pendingAt plans (j + 1) = none)
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧
        Related m site fs plans t' s' ∧ KeepsOthers fs (j + 1) t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.match_peer
    programs policy rel visible actual

/-- Match every actual selection. Only slot zero can omit a source selection, with a strict rank decrease. -/
theorem ranked_match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.ranked_match_step
    programs policy rel safe actual

/-- Match every finite mixed schedule on the actual growing pools. -/
theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (run : Finite.Steps (installed m site).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram s matched s' ∧ Policy m fs' ∧ Related m site fs' plans' t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.match_steps
    programs policy rel safe run

/-- Transfer reachable safety and return observations at physical slots, including appended children. -/
theorem adequacy {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Finite.Adequacy (installed m site) t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.adequacy
    programs policy rel safe

/-- Transfer fair rounds using ranked reblocking on the original growing pools. -/
theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (target : Fair.Run (installed m site).targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run (installed m site).sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry.match_rounds
    programs policy rel safe target fair

end Entry

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
