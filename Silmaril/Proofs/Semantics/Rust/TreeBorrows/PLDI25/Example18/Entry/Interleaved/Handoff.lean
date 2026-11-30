module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Handoff

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open PhaseScheduler (Model RelatedPrograms entryS)
open PhaseScheduler.Peer (pool Related Script)
open Scheduled (SourceContinuation)

theorem transport_suffix {m : Model} (programs : RelatedPrograms m)
    {start last : Example18.Pool} {schedule : List Nat}
    (syntaxOk : ∀ {i : Nat} {e : Source.Expr}, start.threads[i]? = some (.inl e) → SourceContinuation m e)
    (steps : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) start schedule last) :
    Concurrent.PoolSteps (Activation.Step m.sourceProgram) start schedule last ∧
      (∀ {i : Nat} {e : Source.Expr}, last.threads[i]? = some (.inl e) → SourceContinuation m e) := by
  induction steps with
  | refl => exact ⟨.refl, syntaxOk⟩
  | @cons start _ _ i _ first _ ih =>
    cases first with
    | @run e next state found step =>
      obtain ⟨activation, preserved⟩ := Scheduled.continuation_step programs (syntaxOk found) step
      have after {j : Nat} {e' : Source.Expr} (lookup : (start.replace i next state).threads[j]? = some (Sum.inl e')) :
          SourceContinuation m e' := by
        change (start.threads.set i next)[j]? = some (.inl e') at lookup
        by_cases same : i = j
        · subst j
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at lookup
          exact preserved _ (Option.some.inj lookup)
        · rw [List.getElem?_set_ne same] at lookup
          exact syntaxOk lookup
      obtain ⟨tail, final⟩ := ih after
      exact ⟨.cons (.run found activation) tail, final⟩

theorem source_handoff_safe {m : Model} (programs : RelatedPrograms m)
    {initial handoff : Example18.Pool} {schedule : List Nat}
    (steps : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) initial schedule handoff)
    (grammar : ∀ {i : Nat} {e : Source.Expr}, handoff.threads[i]? = some (.inl e) → SourceContinuation m e)
    (safe : Concurrent.PoolSafe (Scheduled.Step m.sourceProgram) initial) :
    Concurrent.PoolSafe (Activation.Step m.sourceProgram) handoff := by
  intro _ _ later _ _ lookup
  have inRuntime := Scheduled.Adequacy.lift_run later
  have post := (transport_suffix programs grammar inRuntime).2 lookup
  obtain ⟨next, state, edge⟩ := safe (Scheduled.Adequacy.append_steps steps inRuntime) lookup
  exact ⟨next, state, (Scheduled.continuation_step programs post edge).1⟩

private theorem script_syntax {m : Model} {p : Sparse.Place} {eT eS : Source.Expr}
    (script : Script m.scalarRel p eT eS) : SourceContinuation m eS := by
  induction script with
  | done => trivial
  | write _ _ ih => exact ⟨rfl, ⟨trivial, trivial⟩, ih⟩

theorem reserved_peer_grammar {m : Model} {p : Sparse.Place} {s : Sparse.State} {peerT peerS : Thread}
    (peer : Related m.scalarRel p peerT peerS) {i : Nat} {e : Source.Expr}
    (lookup : (pool (entryS m s) peerS).threads[i]? = some (.inl e)) :
    SourceContinuation m e := by
  cases i with
  | zero =>
    have eq := Option.some.inj lookup
    cases eq
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, rfl, ⟨trivial, trivial⟩,
      rfl, Or.inr ⟨rfl, rfl⟩, rfl, ⟨trivial, trivial⟩, rfl, trivial, rfl, trivial, trivial⟩
  | succ i =>
    cases i with
    | zero =>
      have eq : peerS = .inl e := Option.some.inj lookup
      subst peerS
      cases peer with
      | write _ tail => exact ⟨rfl, ⟨trivial, trivial⟩, script_syntax tail⟩
      | bind tail => exact ⟨rfl, trivial, script_syntax tail⟩
    | succ i => simp [pool] at lookup

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Handoff
