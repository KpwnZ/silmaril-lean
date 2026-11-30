module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Thms
public import Silmaril.Semantics.ITree.Trace.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Correspondence

/-! # Literal Unit regions in the ordered weak-tree semantics

The dispatcher and the existing LambdaSSA weak-tree runner agree at the
actual public selectors. Pending tags and ordered returns correspond to
finite ITree observations, including pending requests whose replies all
spin. The extra prefix observations in the ITree order follow from the
pending observation at the last request.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree

open Silmaril.Elgot.ITree (TraceLE HasTrace vis ret diverge)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

variable {N M m : Nat}

/-- The operator on the exact literal region is the existing weak-tree runner. -/
theorem runRegion_eq_run (g : UnitTable N m) (a : Bool → ResidualAction N m) (q : Bool) :
    runRegion g a q = run g (a q) :=
  runRegion_eq_proof g a q

theorem run_exit (g : UnitTable N m) (i : Fin m) (b : Bool) :
    run g (.exit i b) = ret (i.val, encodeBit (bit b)) :=
  run_exit_proof g i b

theorem run_spin (g : UnitTable N m) : run g (.jump 0) = diverge :=
  run_spin_proof g

theorem run_request (g : UnitTable N m) (i : Fin N) :
    run g (.jump i.succ) =
      vis (Silmaril.Elgot.ITree.Finite.Event.ask (g.opcode i, g.query i))
        (fun reply => run g (g.reply i reply.1 reply.2)) :=
  run_request_proof g i

theorem hasTrace_observation {A : Type} (t : Silmaril.Elgot.ITree.Tree Events A)
    (p : Silmaril.Elgot.ITree.Trace Events A) :
    HasTrace t p ↔ match observation p with
      | none => True
      | some (r,w) => HasTrace t (trace w r) :=
  hasTrace_observation_proof t p

/-- Each completed exchange records the opcode, query, reply tag and reply
payload. The last observation is either a pending request or a positional
return with its exact encoded payload. -/
theorem outcomes_trace (g : UnitTable N m) (a : ResidualAction N m) (w : Word)
    (r : Except RequestTag Result) :
    (r,w) ∈ (action g.row a).outcomes ↔ HasTrace (run g a) (trace w r) :=
  outcomes_trace_proof g a w r

theorem runRegion_hasTrace (g : UnitTable N m) (a : Bool → ResidualAction N m) (q : Bool)
    (w : Word) (r : Except RequestTag Result) :
    HasTrace (runRegion g a q) (trace w r) ↔ (r,w) ∈ (observe (g.enter a) q).outcomes := by
  rw [runRegion_eq_run, UnitTable.enter, selected_observe]
  exact (outcomes_trace g (a q) w r).symm

theorem action_traceLE_iff (g : UnitTable N m) (h : UnitTable M m)
    (a : ResidualAction N m) (b : ResidualAction M m) :
    TraceLE (run g a) (run h b) ↔ (action g.row a).outcomes ⊆ (action h.row b).outcomes :=
  action_traceLE_iff_proof g h a b

theorem runRegion_traceLE_iff (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) (q : Bool) :
    TraceLE (runRegion g a q) (runRegion h b q) ↔
      (observe (g.enter a) q).outcomes ⊆ (observe (h.enter b) q).outcomes := by
  rw [runRegion_eq_run, runRegion_eq_run, UnitTable.enter, UnitTable.enter, selected_observe, selected_observe]
  exact action_traceLE_iff g h (a q) (b q)

/-- The existing executable directional checker decides the existing weak
ITree trace order for this event interpretation at both public inputs. -/
theorem included_iff_traceLE (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) :
    Check.Refinement.included g h a b = true ↔
      ∀ q, TraceLE (runRegion g a q) (runRegion h b q) :=
  Check.Refinement.included_eq_true_iff.trans
    (forall_congr' fun q => (runRegion_traceLE_iff g h a b q).symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
