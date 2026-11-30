module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Mask
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Simulation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank)

theorem mask_length (plans : Plans) (pool : Pool) :
    (mask plans pool).threads.length = pool.threads.length :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.mask_length plans pool

theorem mask_lookup (plans : Plans) (p : Pool) (i : Nat) :
    (mask plans p).threads[i]? =
      p.threads[i]?.map (fun t => if (pendingAt plans i).isSome then .inr (.val []) else t) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.mask_lookup plans p i

theorem mask_visible {plans : Plans} (p : Pool) {i : Nat} (visible : pendingAt plans i = none) :
    (mask plans p).threads[i]? = p.threads[i]? :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.mask_visible p visible

theorem visible_of_running {plans : Plans} {p : Pool} {i : Nat} {e : Source.Expr}
    (running : (mask plans p).threads[i]? = some (.inl e)) : pendingAt plans i = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.visible_of_running
    running

theorem mask_replace {plans : Plans} (p : Pool) {i : Nat} (visible : pendingAt plans i = none)
    (next : Thread) (state : Sparse.State) :
    (mask plans p).replace i next state = mask plans (p.replace i next state) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.mask_replace p visible next state

theorem at_pending_iff {plans : Plans} {j : Nat} {plan : Plan} :
    pendingAt plans (j + 1) = some plan ↔ plans[j]? = some (some plan) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.at_pending_iff

theorem consume_pending_other {plans : Plans} {j k : Nat} {plan : Plan}
    (found : (consume plans j)[k]? = some (some plan)) :
    k ≠ j ∧ plans[k]? = some (some plan) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.consume_pending_other found

/-- The selected parent becomes an ordinary slot. -/
theorem consume_selected {plans : Plans} {j : Nat} (bound : j < plans.length) :
    (consume plans j)[j]? = some none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.consume_selected
    bound

/-- The appended child has no pending certificate. -/
theorem consume_child (plans : Plans) (j : Nat) :
    (consume plans j)[plans.length]? = some none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.consume_child
    plans j

/-- Every other old certificate remains at the same index. -/
theorem consume_other (plans : Plans) {j k : Nat} (apart : k ≠ j) (old : k < plans.length) :
    (consume plans j)[k]? = plans[k]? :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.consume_other
    plans apart old

/-- Each selected fork consumes exactly one pending certificate. -/
theorem consume_count {plans : Plans} {j : Nat} {plan : Plan} (atPlan : plans[j]? = some (some plan)) :
    remaining (consume plans j) + 1 = remaining plans :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.consume_count
    atPlan

/-- Match a real selected fork by one source fork. All other certificates retain their
indices and splits, and the new child has a checked ordinary frame. -/
theorem match_birth {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {j : Nat}
    {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (related : Related m fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth m.sourceProgram (j + 1) plan t s t' s' ∧
        Related m (splitFootprints fs j plan.parent plan.child) (consume plans j) t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.match_birth
    policy related atPlan actual

/-- An ordinary selected step matches on the actual pools and preserves the pending
family. -/
theorem ordinary_step {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {i : Nat}
    {spawned : List Source.Expr} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (visible : pendingAt plans i = none) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
    ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Related m fs plans t' s' ∧ (n = 0 → physicalRank t' i < physicalRank t i) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.ordinary_step
    programs policy related safe visible actual

/-- Observe a return at its physical index. -/
theorem returns {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool} {i : Nat} {v : Source.Result}
    (programs : RelatedPrograms m) (related : Related m fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.returns
    programs related found

/-- A stutter is ordinary and decreases the selected rank. Each birth takes
one source step and spends one certificate. Surviving certificates were never selected. -/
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
        plans[j]? = some (some plan) ∧ j + 1 ≠ i :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.ranked_match_step
    programs policy related safe actual

/-- Every certificate at the endpoint was present at the start and its
physical index was omitted by the actual target schedule. -/
theorem match_steps_retaining {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      ∀ {j plan}, plans'[j]? = some (some plan) →
        plans[j]? = some (some plan) ∧ j + 1 ∉ schedule :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.match_steps_retaining
    programs policy related safe run

/-- Match any selected edge under the current policy and certificate list. -/
theorem match_step {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {i : Nat}
    {spawned : List Source.Expr} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.match_step
    programs policy related safe actual

/-- Match any finite schedule and account for each new slot by an initially pending
certificate. -/
theorem match_steps {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.match_steps
    programs policy related safe run

/-- Transfer finite safety and returns under safe actual source executions. -/
theorem adequacy {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) : Finite.Adequacy m t s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.adequacy
    programs policy related safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
