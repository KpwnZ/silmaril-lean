module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

open ProtectorEnd

/-- Invert the composed contextual `EndCall` step at the Example 18 site.
The continuation is the pending let of poison. The successor records the exact
permission fold and call removal. -/
theorem step_exit_iff {call : CallId} {s s' : Sparse.State} {next : Thread} :
    Step s (exit call) next s' ↔
      next = .inl afterExit ∧ ∃ plan blocks, call ∈ s.calls ∧ plan.Covers s.blocks call ∧
        accessAll s.blocks s.calls call plan = some blocks ∧
        s' = { s with blocks, calls := s.calls.filter (· != call) } :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.step_exit_iff

/-- The continuation discards the poison result and returns the empty value. -/
theorem after_exit_step (s : Sparse.State) : Step s afterExit (.inr (.val [])) s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.after_exit_step s

/-- Publish the unique Active singleton and empty the call payload, as in
`steps_opt.v:sim_make_unique_public, sim_protected_unprotect_public`.
The proof transports all public and private heap clauses. -/
theorem publish_singleton {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc : Location}
    (related : StateRel scalarRel view owners target source)
    (singleton : owners call = some [(tag, loc)])
    (publicByte : PublicAt scalarRel target.heap source.heap loc) :
    StateRel scalarRel (view.publish tag) (owners.emptyPayload call) target source ∧
      Published scalarRel (owners.emptyPayload call) target source call loc :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.publish_singleton related singleton publicByte

/-- The pure operational obligation at `steps_refl_endcall.v:sim_endcall_own`
for the activated singleton in Example 18. The target can step. Every target
exit is matched by one source step, and the forward state relation and public
scalar survive deletion of the owned call token. -/
theorem match_published_exit {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc : Location}
    (related : StateRel scalarRel view owners target source)
    (published : Published scalarRel owners target source call loc)
    (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) :
    (∃ target', Step target (exit call) (.inl afterExit) target') ∧
    ∀ {next target'}, Step target (exit call) next target' →
      next = .inl afterExit ∧
        ∃ source', Concurrent.LocalSteps Step 1 (.inl (exit call)) source (.inl afterExit) source' ∧
          StateRel scalarRel view (owners.erase call) target' source' ∧
          PublicAt scalarRel target'.heap source'.heap loc :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.match_published_exit related published wf retag

/-- Select the same thread once on each side and carry its continuation
evidence and every peer's evidence through the state and call-map update. -/
theorem match_published_exit_in_pool {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {threadRel : Nat → Thread → Thread → Prop}
    {target source target' : Pool} {call : CallId} {tag : Tag} {loc : Location} {i : Nat}
    (related : PoolRel scalarRel view owners threadRel target source)
    (published : Published scalarRel owners target.state source.state call loc)
    (wf : Source.StateWF source.state)
    (retag : ActivatedRetag source.state call tag loc)
    (targetAt : target.threads[i]? = some (.inl (exit call)))
    (sourceAt : source.threads[i]? = some (.inl (exit call)))
    (continuation : threadRel i (.inl afterExit) (.inl afterExit))
    (step : Concurrent.PoolStep Step target i target') :
    ∃ source', Concurrent.PoolSteps Step source [i] source' ∧
      PoolRel scalarRel view (owners.erase call) threadRel target' source' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.match_published_exit_in_pool
    related published wf retag targetAt sourceAt continuation step

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
