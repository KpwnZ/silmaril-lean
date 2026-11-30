module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Shared
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Resources
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The FnEntry retag records the shared tag and its cell in the current call's
exclusive token. The public heaplet lets the caller clear that logical entry
at return, while retaining the physical protector until the normal call exit.
See frozen
[`sim_body_retag_ref_fn_entry`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L1664-1985)
the protected [`sim_body_copy_protected_r`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/right_step.v#L221),
the cleanup [`vs_state_drop_protector`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/viewshift.v#L21),
and [`ex2_down_sim_fun`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2_down.v#L75-160).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2 (shared shared_pointer shared_live shared_read shared_read_exact)
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

def protectedCell (id : Nat) (loc : Location) : Res.TagLocations :=
  singleton id ((∅ : Res.Locations).insert loc)

abbrev protectorToken (call id : Nat) (loc : Location) : Res :=
  Res.callToken call (protectedCell id loc)

private theorem call_absent {r : Res} {c : CallId} {p : Res.TagLocations}
    (valid : ✓ (r • Res.callToken c p)) : get? r.2 c = none := by
  have cell := Heap.valid_get? (i := c) valid.2
  change ✓ (get? (r.2 • (singleton c (.excl (DiscreteO.mk p)) : Res.CallMapR)) c) at cell
  rw [Heap.get?_op, get?_singleton_eq rfl, comm'] at cell
  cases hf : get? r.2 c with
  | none => rfl
  | some _ =>
    rw [hf] at cell
    exact (Option.not_valid_some_exclN_op_left (n := 0) cell.validN).elim

theorem call_at {r : Res} {c : CallId} {p : Res.TagLocations}
    (valid : ✓ (r • Res.callToken c p)) :
    get? (r • Res.callToken c p).2 c = some (.excl (DiscreteO.mk p)) := by
  change get? (r.2 • (singleton c (.excl (DiscreteO.mk p)) : Res.CallMapR)) c = _
  rw [Heap.get?_op, get?_singleton_eq rfl, call_absent valid]
  rfl

private theorem call_off (r : Res) (p : Res.TagLocations) {c d : CallId} (ne : c ≠ d) :
    get? (r • Res.callToken c p).2 d = get? r.2 d := by
  change get? (r.2 • (singleton c (.excl (DiscreteO.mk p)) : Res.CallMapR)) d = _
  rw [Heap.get?_op, get?_singleton_ne ne]
  cases get? r.2 d <;> rfl

theorem tags_with_call (r : Res) (c : CallId) (p : Res.TagLocations) :
    (r • Res.callToken c p).1 = r.1 :=
  Heap.op_empty_right

theorem scalar_sameTags {a b : Res} {v : Scalar} (tags : a.1 = b.1)
    (rel : Res.ScalarRel a v v) : Res.ScalarRel b v v := by
  cases v with
  | ptr _ _ => simpa only [Res.ScalarRel, tags] using rel
  | _ => exact rel

private theorem exchange_call {r : Res} {s t : State} {c : CallId} {p q : Res.TagLocations}
    (w : Res.Wsat (r • Res.callToken c p) s t)
    (newInv : ∀ id locations, get? q id = some locations → id < t.nextTag ∧
      ∀ loc ∈ locations, ∃ stack perm, t.memory.stacks[loc]? = some stack ∧
        ⟨perm, .tagged id, some c⟩ ∈ stack ∧ perm ≠ .disabled)
    (publicCells : ∀ id (h : Res.HeapletR) (locations : Res.Locations),
      get? (r • Res.callToken c p).1 id = some (Res.TagKind.unique.encode, h) →
      get? p id = some locations → False) :
    Res.Wsat (r • Res.callToken c q) s t := by
  have absent := call_absent w.valid
  have valid : ✓ (r • Res.callToken c q) := by
    refine ⟨w.valid.1, ?_⟩
    change ✓ (r.2 • (singleton c (.excl (DiscreteO.mk q)) : Res.CallMapR))
    rw [comm', ← Heap.insert_eq_singleton_op_singleton absent]
    exact Heap.insert_valid (by trivial) (valid_op_left w.valid).2
  refine ⟨w.sourceWf, w.targetWf, valid, w.tagInv, ?_, w.stateRel.1,
    w.stateRel.2.1, w.stateRel.2.2.1, w.stateRel.2.2.2.1, ?_⟩
  · intro id prot found
    by_cases eq : c = id
    · subst id
      rw [call_at valid] at found
      cases found
      exact ⟨(w.callInv _ _ (call_at w.valid)).1, newInv⟩
    · rw [call_off r q eq] at found
      exact w.callInv _ _ ((call_off r p eq).trans found)
  · intro loc live
    rcases w.stateRel.2.2.2.2 loc live with pub | ⟨id, kind, h, tag, agree, priv⟩
    · exact .inl pub
    · refine .inr ⟨id, kind, h, tag, agree, ?_⟩
      rcases priv with localKind | ⟨uniqueKind, call, protection, locations, old, lookup, atLoc⟩
      · exact .inl localKind
      · subst kind
        by_cases eq : c = call
        · subst call
          rw [call_at w.valid] at old
          cases old
          exact (publicCells id h locations tag lookup).elim
        · exact .inr ⟨rfl, call, protection, locations,
            (call_off r q eq).trans ((call_off r p eq).symm.trans old), lookup, atLoc⟩

/-- Record the singleton protection installed by the actual FnEntry step. -/
theorem install_protector {r : Res} {s t : State} {c id : Nat} {loc : Location} {tail : Stack}
    (w : Res.Wsat (r • Res.callToken c ∅) s t) (bound : id < t.nextTag)
    (head : t.memory.stacks[loc]? = some (⟨.sharedRO, .tagged id, some c⟩ :: tail)) :
    Res.Wsat (r • protectorToken c id loc) s t := by
  apply exchange_call w
  · intro tag locations found
    by_cases same : id = tag
    · subst tag
      rw [protectedCell, get?_singleton_eq rfl] at found
      cases found
      refine ⟨bound, ?_⟩
      intro l mem
      have eq : loc = l := by simpa using mem
      subst l
      exact ⟨_, .sharedRO, head, by simp, by decide⟩
    · rw [protectedCell, get?_singleton_ne same] at found
      contradiction
  · intro _ _ _ _ found
    rw [get?_empty] at found
    contradiction

/-- A public tag's logical protector cannot witness a private location. -/
theorem clear_protector {r : Res} {s t : State} {c id : Nat} {loc : Location}
    (w : Res.Wsat (r • protectorToken c id loc) s t)
    (publicTag : PublicTag (r • protectorToken c id loc) id) :
    Res.Wsat (r • Res.callToken c ∅) s t := by
  apply exchange_call w
  · intro _ _ found
    rw [get?_empty] at found
    contradiction
  · intro tag h locations unique found
    by_cases same : id = tag
    · subst tag
      exact public_not_private publicTag (by intro h; cases h) unique
    · rw [protectedCell, get?_singleton_ne same] at found
      contradiction

/-- Call satisfaction makes the shared tag live after an arbitrary compatible
callee return. Agreement recovers the stored scalar and active SRO prefix. -/
theorem protected_live {r : Res} {s t : State} {c id : Nat} {loc : Location} {v : Scalar}
    (w : Res.Wsat ((r • protectorToken c id loc) • shared id loc v) s t) :
    t.memory.heap[loc]? = some v ∧ s.memory.heap[loc]? = some v ∧
      ∃ stack, t.memory.stacks[loc]? = some stack ∧ id ∈ Res.activeSRO stack := by
  have valid := w.valid
  have owner := call_at (valid_op_left valid)
  have whole := Res.call_lookup_op_left valid owner
  have callInv := (w.callInv c (protectedCell id loc) whole).2
  have lookup : get? (protectedCell id loc) id = some ((∅ : Res.Locations).insert loc) :=
    get?_singleton_eq rfl
  obtain ⟨stack, perm, atLoc, mem, enabled⟩ := (callInv _ _ lookup).2 loc (by simp)
  exact shared_live w ⟨stack, perm, some c, atLoc, mem, enabled⟩

/-- The target can load the protected shared cell without a source step. Its
borrow stack and scalar heap stay fixed. -/
theorem protected_target_read {fs : FunctionEnv} {r : Res} {s t : State} {c id : Nat}
    {loc : Location} {v : Scalar}
    (w : Res.Wsat ((r • protectorToken c id loc) • shared id loc v) s t) :
    ThreadStep fs (.copy (.place loc (.tagged id) (.fixedSize 1)), t) (.value [v], t) := by
  obtain ⟨heap, _, stack, found, active⟩ := protected_live w
  exact shared_read heap found active w.targetWf

theorem protected_target_exact {fs : FunctionEnv} {r : Res} {s t t' : State} {c id : Nat}
    {loc : Location} {v : Scalar} {out : Expr}
    (w : Res.Wsat ((r • protectorToken c id loc) • shared id loc v) s t)
    (step : ThreadStep fs (.copy (.place loc (.tagged id) (.fixedSize 1)), t) (out, t')) :
    out = .value [v] ∧ t' = t := by
  obtain ⟨heap, _, stack, found, active⟩ := protected_live w
  exact shared_read_exact heap found active step

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down
