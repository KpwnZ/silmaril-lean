module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Classification
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Replay
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Observation

/-! # Replay of closed silent components

Every deterministic silent orbit either reaches an exact ordered
return or request state, or follows silent transfers forever and
repeats a state. A closed certificate marks any subset that only
transfers within itself. A certificate exists that marks all and
only the diverging states.

Regroup the written Bit states as Unit tags. The class map sends
marked tags to one canonical silent row and maps the others to copies
of their written rows. The one-step square is an equation of default
Paper. The existing opt-in class-fold law then gives equality of
entered loops and literal replay via guarded readback. Validity is
in the existing coherent shared-tensor strong Elgot Freyd models
with central unit.

A marked entry has neither a pending visible request nor an ordered
return in the prefix observation. Unmarked finite
forwarding paths remain in this literal comparison. Reflection
after a request whose continuation can reach the canonical silent
row needs a residual comparison admitting that third action.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open TwoExitPoll (encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

variable {K N m : Nat}

theorem Table.enter_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  .cfg (fun _ => Bit) (.br (at_header i) (.var (i := 0) rfl))
    (fun j => (t.program j).written_typed emptyHistory)

theorem Table.source_typed (t : Table K m) : ValueBranches [Bit] t.source (Bits m) :=
  t.enter_typed t.start

theorem unit_cfg_typed (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) :
    ValueBranches [Bit] (unitCFG rows entry) (Bits m) :=
  unit_cfg_typed_proof rows entry

theorem spin_typed (m : Nat) : ValueBranches [Bit] (spinCFG m) (Bits m) :=
  unit_cfg_typed _ _

theorem Closed.collapsed_typed {t : Table K m} (c : Closed t) (i : Fin (K+1)) :
    ValueBranches [Bit] (c.collapsed i) (Bits m) :=
  unit_cfg_typed _ _

theorem Table.orbit_after_hop (t : Table K m) {s v : State K}
    (hop : t.silentStep s = .inr v) (n : Nat) : t.orbit s (n+1) = t.orbit v n :=
  orbit_shift_proof t hop n

theorem Table.orbit_classification (t : Table K m) (s : State K) :
    (∃ n r, t.silentStep (t.orbit s n) = .inl r) ∨
      (t.Diverges s ∧ ∃ i j, i < j ∧ t.orbit s i = t.orbit s j) :=
  orbit_classification_proof t s

theorem Closed.diverges {t : Table K m} (c : Closed t) {s : State K} (h : c.marked s = true) :
    t.Diverges s :=
  closed_diverges_proof c h

theorem Table.all_divergent_closed (t : Table K m) :
    ∃ c : Closed t, ∀ s, c.marked s = true ↔ t.Diverges s :=
  all_divergent_closed_proof t

/-- Collapse a closed silent component while preserving the literal
request and return behavior outside the component. -/
theorem Closed.collapse_replay {t : Table K m} (c : Closed t) (i : Fin (K+1)) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i) (c.collapsed i) (Bits m) :=
  collapse_replay_proof c i

theorem Closed.collapse_valid {t : Table K m} (c : Closed t) (i : Fin (K+1)) :
    Valid (t.enter_typed i).hasType (c.collapsed_typed i).hasType :=
  WithPhaseUniformity.valid_of_eqv false (c.collapse_replay i)
    (t.enter_typed i).hasType (c.collapsed_typed i).hasType

theorem Closed.prefix_collapsed {t : Table K m} (c : Closed t) (i : Fin (K+1)) (b : Bool) :
    prefixObserve (t.enter i) b = prefixObserve (c.collapsed i) b :=
  prefix_eq_of_valid (c.collapse_valid i) b

/-- Read back the single literal silent row when both public inputs
enter it, independently of all other allocated rows. -/
theorem literal_spin_replay (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1))
    (spin : rows 0 = spinPlan N m) (selected : ∀ b, entry b = 0) :
    WithPhaseUniformity.Eqv false [Bit] (unitCFG rows entry) (spinCFG m) (Bits m) :=
  literal_spin_replay_proof rows entry spin selected

theorem Closed.cycle_to_spin {t : Table K m} (c : Closed t) (i : Fin (K+1))
    (closed : ∀ b, c.marked (i,b) = true) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i) (spinCFG m) (Bits m) :=
  cycle_to_spin_proof c i closed

theorem spin_prefix_empty (m : Nat) (b : Bool) :
    (prefixObserve (spinCFG m) b).outcomes = ∅ :=
  prefix_of_spin_entry_proof _ _ b rfl rfl

/-- One public input suffices for the original empty observation.
No constraint is placed on the other public input. -/
theorem Closed.prefix_empty {t : Table K m} (c : Closed t) (i : Fin (K+1)) (b : Bool)
    (h : c.marked (i,b) = true) :
    (prefixObserve (t.enter i) b).outcomes = ∅ := by
  rw [c.prefix_collapsed i b]
  exact prefix_of_spin_entry_proof _ _ b rfl (by simp only [Closed.index, h, ite_true])

theorem Table.divergent_prefix_empty (t : Table K m) (i : Fin (K+1)) (b : Bool)
    (h : t.Diverges (i,b)) : (prefixObserve (t.enter i) b).outcomes = ∅ :=
  (t.all_divergent_closed).elim (fun c hc => c.prefix_empty i b ((hc (i,b)).2 h))

theorem unit_prefix_silent_jump (rows : Fin (N+1) → Plan N m)
    (entry : Bool → Fin (N+1)) (b : Bool) {i j : Fin (N+1)} {q : Bool}
    (selected : entry b = i) (hop : rows i = .stop (.jump j q)) :
    prefixObserve (unitCFG rows entry) b = prefixObserve (unitCFG rows (fun _ => j)) b :=
  prefix_silent_jump_proof rows entry b selected hop

theorem unit_prefix_request_exit (rows : Fin (N+1) → Plan N m)
    (entry : Bool → Fin (N+1)) (b : Bool) {i : Fin (N+1)} {op q : Bool}
    {e : Fin m} {v : Bool} {ft tf tt : Plan N m}
    (selected : entry b = i) (row : rows i = .ask op q (.stop (.exit e v)) ft tf tt) :
    (.ok (e.val, encodeBit (bit v)), FreeMonoid.of (event op q (false,false))) ∈
      (prefixObserve (unitCFG rows entry) b).outcomes :=
  prefix_request_exit_proof rows entry b selected row

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
