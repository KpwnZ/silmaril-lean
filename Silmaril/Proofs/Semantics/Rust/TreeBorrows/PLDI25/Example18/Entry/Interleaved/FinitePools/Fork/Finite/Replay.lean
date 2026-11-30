module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (SourceGrammar transport_suffix)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Finite
open PhaseScheduler (Model RelatedPrograms)
open Concurrent (PoolStep PoolSteps PoolSafe)

theorem append {program : OpenCall.Program} {p q r : Pool} {a b : List Nat}
    (first : Steps program p a q) (rest : Steps program q b r) : Steps program p (a ++ b) r := by
  induction first with
  | refl => exact rest
  | cons edge _ ih => exact .cons edge (ih rest)

theorem reachable_safe {program : OpenCall.Program} {initial reached : Pool} {schedule : List Nat}
    (safe : Safe program initial) (reaches : Steps program initial schedule reached) : Safe program reached := by
  intro _ _ further _ _ found
  exact safe (append reaches further) found

theorem of_scheduled {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (run : PoolSteps (Scheduled.Step program) p schedule q) : Steps program p schedule q := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih => exact .cons (empty_step_iff.mpr edge) ih

theorem selected_lookup {program : OpenCall.Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (step : Step program p i spawned q) : ∃ e, p.threads[i]? = some (.inl e) := by
  cases step with
  | run found _ => exact ⟨_, found⟩

/-- The other results of extending the head relation are exact forks. -/
theorem empty_or_focus {program : OpenCall.Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (step : Step program p i spawned q) :
    spawned = [] ∨ ∃ frames child, p.threads[i]? = some (.inl (Source.fill frames (.fork child))) := by
  obtain ⟨lookup, frames, redex, reduct, input, _, head⟩ := step
  cases head with
  | fork => exact .inr ⟨frames, _, input ▸ lookup⟩
  | scheduled head =>
    left
    rcases head with head | (head | head) | head
    · cases head with
      | alloc => rfl
      | entry head =>
        cases head with
        | initCallIS => rfl
        | retagIS => rfl
        | copyBind head => cases head <;> rfl
        | openCall head => cases head with
          | pure head => cases head <;> rfl
          | write => rfl
    · cases head with
      | letPS => rfl
      | headImpure rule _ => cases rule <;> rfl
    · cases head with
      | letPS => rfl
      | headImpure rule _ => cases rule; rfl
    · cases head with
      | copyBind head => cases head <;> rfl
      | derefPS => rfl

theorem empty_of_ready {program : OpenCall.Program} {p q : Pool} {i : Nat} {e : Source.Expr}
    {spawned : List Source.Expr} (found : p.threads[i]? = some (.inl e))
    (ready : Concurrent.Reducible (Scheduled.Step program) p.state e)
    (step : Step program p i spawned q) : spawned = [] := by
  rcases empty_or_focus step with empty | ⟨frames, child, fork⟩
  · exact empty
  · obtain ⟨_, _, edge⟩ := ready
    exact (Scheduled.no_fork_focus edge (Sum.inl.inj (Option.some.inj (found.symm.trans fork)))).elim

private theorem grammar_hole {m : Model} (f : Source.Frame) (e : Source.Expr)
    (whole : Scheduled.SourceContinuation m (f.fill e)) : Scheduled.SourceContinuation m e := by
  cases f <;> simp only [Source.Frame.fill, Scheduled.SourceContinuation] at whole
  case callL =>
    rcases whole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial
  case callR =>
    rcases whole with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases m.argFS <;> trivial
    · cases m.argGS <;> trivial
  all_goals first | exact whole | exact whole.1 | exact whole.2 | exact whole.2.1 | contradiction

private theorem grammar_fill {m : Model} (frames : List Source.Frame) (redex : Source.Expr)
    (whole : Scheduled.SourceContinuation m (Source.fill frames redex)) : Scheduled.SourceContinuation m redex := by
  induction frames generalizing redex with
  | nil => exact whole
  | cons frame rest ih => exact grammar_hole frame redex (ih (frame.fill redex) whole)

private theorem ordinary_of_grammar {m : Model} {s q : Pool} {i : Nat} {spawned : List Source.Expr}
    (grammar : SourceGrammar m s) (edge : Step m.sourceProgram s i spawned q) : spawned = [] := by
  rcases empty_or_focus edge with empty | ⟨frames, child, located⟩
  · exact empty
  · exact (grammar_fill frames (.fork child) (grammar located)).elim

theorem scheduled_safe {m : Model} (programs : RelatedPrograms m) {s : Pool}
    (safe : Safe m.sourceProgram s) (grammar : SourceGrammar m s) :
    PoolSafe (Scheduled.Step m.sourceProgram) s := by
  intro _ last run i e found
  have after : SourceGrammar m last := (transport_suffix programs grammar run).2
  obtain ⟨spawned, q, edge⟩ := safe (of_scheduled run) found
  have empty := ordinary_of_grammar after edge
  subst spawned
  cases empty_step_iff.mp edge with
  | run lookup step =>
    cases Option.some.inj (found.symm.trans lookup)
    exact ⟨_, _, step⟩

/-- A returned slot stands in for the pending fork only in the old matcher.
The runtime and its runs continue to use the original pools. -/
@[expose] def mask (p : Pool) (j : Nat) : Pool :=
  p.replace j (.inr (.val [])) p.state

theorem mask_length (p : Pool) (j : Nat) : (mask p j).threads.length = p.threads.length :=
  List.length_set

theorem mask_self {p : Pool} {j : Nat} (bound : j < p.threads.length) :
    (mask p j).threads[j]? = some (.inr (.val [])) := List.getElem?_set_self bound

theorem mask_other (p : Pool) {i j : Nat} (apart : i ≠ j) :
    (mask p j).threads[i]? = p.threads[i]? := List.getElem?_set_ne apart.symm

private theorem mask_replace (p : Pool) {i j : Nat} (apart : i ≠ j)
    (next : Thread) (state : Sparse.State) :
    (mask p j).replace i next state = mask (p.replace i next state) j := by
  simp only [mask, Concurrent.Pool.replace, List.set_comm _ _ apart.symm]

theorem scheduled_mask_edge {program : OpenCall.Program} {p q : Pool} {i j : Nat} (apart : i ≠ j)
    (edge : PoolStep (Scheduled.Step program) p i q) :
    PoolStep (Scheduled.Step program) (mask p j) i (mask q j) := by
  cases edge with
  | run found step =>
    rw [← mask_replace _ apart]
    exact .run ((mask_other p apart).trans found) step

theorem replay_mask {program : OpenCall.Program} {p shadowLast : Pool} {j : Nat}
    {schedule : List Nat} (bound : j < p.threads.length)
    (run : PoolSteps (Scheduled.Step program) (mask p j) schedule shadowLast) :
    ∃ q, Steps program p schedule q ∧ shadowLast = mask q j ∧
      q.threads[j]? = p.threads[j]? ∧ q.threads.length = p.threads.length := by
  induction schedule generalizing p shadowLast with
  | nil =>
    cases run
    exact ⟨p, .refl, rfl, rfl, rfl⟩
  | cons i schedule ih =>
    cases run with
    | cons edge rest =>
      cases edge with
      | @run e next state found step =>
        have apart : i ≠ j := by
          rintro rfl
          rw [mask_self bound] at found
          cases found
        rw [mask_replace _ apart] at rest
        obtain ⟨q, steps, endpoint, kept, length⟩ := ih (by simpa [Concurrent.Pool.replace] using bound) rest
        have atReal := (mask_other p apart).symm.trans found
        refine ⟨q, .cons (empty_step_iff.mpr (.run atReal step)) steps, endpoint, ?_, ?_⟩
        · exact kept.trans (List.getElem?_set_ne apart)
        · exact length.trans List.length_set

/-- Transport actual source safety even if a pending fork is masked during
an ordinary match. Every query replays a real finite prefix, and grammar
inversion excludes spawning at its queried ordinary slot. -/
theorem masked_safe {m : Model} (programs : RelatedPrograms m) {p : Pool} {j : Nat}
    (bound : j < p.threads.length) (safe : Safe m.sourceProgram p)
    (grammar : SourceGrammar m (mask p j)) :
    PoolSafe (Scheduled.Step m.sourceProgram) (mask p j) := by
  intro _ shadowLast run i e found
  have after := (transport_suffix programs grammar run).2 found
  obtain ⟨last, replay, rfl, _, length⟩ := replay_mask bound run
  have apart : i ≠ j := by
    rintro rfl
    rw [mask_self (length.symm ▸ bound)] at found
    cases found
  obtain ⟨spawned, q, edge⟩ := safe replay ((mask_other last apart).symm.trans found)
  have empty : spawned = [] := by
    rcases empty_or_focus edge with empty | ⟨frames, child, fork⟩
    · exact empty
    · have eq := Sum.inl.inj (Option.some.inj (found.symm.trans ((mask_other last apart).trans fork)))
      exact (grammar_fill frames (.fork child) (eq ▸ after)).elim
  subst spawned
  cases empty_step_iff.mp edge with
  | run lookup step =>
    cases Option.some.inj (((mask_other last apart).symm.trans found).symm.trans lookup)
    exact ⟨_, _, step⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite
