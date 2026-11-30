module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Model
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Execution

/-! # Ordered traces with a pending opcode and query

A request in the tagged ordered-trace Kleisli model can either stop
before a reply or continue with any of the four replies. Stopping
records the opcode and query without adding an exchange to the word.
The categorical model has the existing typing coherence and uses
the same shared tensor and central unit as the opcode-only model.
The literal evaluator agrees with the typed arrow after encoding the
ordered return, and replay preserves this observation.

An empty word at a request determines both operands of the pending
tag. A complete exchange selects the exact reply continuation.
A finite path may end at a pending request regardless of whether
any reply at that request can lead to another observation.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Answer Bit bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Categorical (RegionTypingCoherent)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

variable {K N m : Nat} {A : Type}

theorem model_coherent :
    let _ := categoricalInstructions
    RegionTypingCoherent (Φ := signature.Instr) (typeJ (m := Trace)) types :=
  coherent_proof

theorem typed_eq_observe {r : Region signature.Instr} {L : LCtx (Ty Empty)}
    (h : HasType [Bit] r L) (b : Bool) :
    observeTyped h b = observe r b :=
  typed_eq_observe_proof h b

/-- The observer is a test of the existing coherent shared-tensor
central-unit strong Elgot Freyd validity. -/
theorem observe_eq_of_valid {r s : Region signature.Instr} {L : LCtx (Ty Empty)}
    {hr : HasType [Bit] r L} {hs : HasType [Bit] s L} (h : Valid hr hs) (b : Bool) :
    observe r b = observe s b :=
  observe_eq_of_valid_proof h b

theorem selected_observe (rows : Fin (N+1) → Plan N m) (seeds : Bool → ResidualAction N m) (b : Bool) :
    observe (selectedUnitCFG rows seeds) b = action rows (seeds b) :=
  selected_observe_proof rows seeds b

theorem unit_observe (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) (b : Bool) :
    observe (unitCFG rows entry) b = action rows (.jump (entry b)) :=
  selected_observe rows (fun x => .jump (entry x)) b

theorem observe_collapsed {t : Table K m} (c : Closed t) (i : Fin (K+1)) (b : Bool) :
    observe (t.enter i) b = action c.row (.jump (c.index (i,b))) :=
  (observe_eq_of_valid (c.collapse_valid i) b).trans (unit_observe _ _ b)

theorem observe_normalized {t : Table K m} (c : Closed t) (h : RankedHops c.row) (i : Fin (K+1)) (b : Bool) :
    observe (t.enter i) b = action h.normalRows (h.resolve (c.index (i,b))) :=
  (observe_eq_of_valid (c.normalize_valid h i) b).trans (selected_observe _ _ b)

theorem action_jump (rows : Fin (N+1) → Plan N m) (j : Fin (N+1)) :
    action rows (.jump j) = plan rows (rows j) :=
  action_jump_proof rows j

theorem action_exit (rows : Fin (N+1) → Plan N m) (i : Fin m) (b : Bool) :
    (action rows (.exit i b)).outcomes = {(.ok (i.val, encodeBit (bit b)), (1 : Word))} :=
  action_exit_proof rows i b

theorem plan_stop (rows : Fin (N+1) → Plan N m) (a : Transfer N m) :
    plan rows (.stop a) = action rows (unitAction a) :=
  plan_stop_proof rows a

theorem request_bind_outcomes (op q : Bool) (next : value Answer → Trace A)
    (r : Except RequestTag A) (w : Word) :
    (r,w) ∈ (request op (bit q) >>= next).outcomes ↔
      (r = .error (op,q) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (next (answer tag pl)).outcomes ∧
        FreeMonoid.of (event op q (tag,pl)) * tail = w :=
  request_bind_outcomes_proof op q next r w

theorem plan_ask_outcomes (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m)
    (r : Except RequestTag Result) (w : Word) :
    (r,w) ∈ (plan rows (.ask op q a b c d)).outcomes ↔
      (r = .error (op,q) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (plan rows (arm tag pl a b c d)).outcomes ∧
        FreeMonoid.of (event op q (tag,pl)) * tail = w :=
  plan_ask_outcomes_proof rows op q a b c d r w

theorem pending_at_empty (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m)
    (r : Except RequestTag Result) :
    (r, (1 : Word)) ∈ (plan rows (.ask op q a b c d)).outcomes ↔ r = .error (op,q) :=
  pending_at_empty_proof rows op q a b c d r

theorem exchange_reply (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m)
    (tag pl : Bool) (r : Except RequestTag Result) (w : Word) :
    (r, FreeMonoid.of (event op q (tag,pl)) * w) ∈ (plan rows (.ask op q a b c d)).outcomes ↔
      (r,w) ∈ (plan rows (arm tag pl a b c d)).outcomes :=
  exchange_reply_proof rows op q a b c d tag pl r w

/-- Equality at two request roots matches the pending opcode and
operand, then compares all four exact reply continuations. -/
theorem request_eq_iff_step {M : Nat} (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    (op q op' q' : Bool) (a b c d : Plan N m) (a' b' c' d' : Plan M m) :
    plan rows (.ask op q a b c d) = plan other (.ask op' q' a' b' c' d') ↔
      op = op' ∧ q = q' ∧
        ∀ tag pl, plan rows (arm tag pl a b c d) = plan other (arm tag pl a' b' c' d') :=
  request_eq_iff_step_proof rows other op q op' q' a b c d a' b' c' d'

/-- Every certified finite path to a pending request is observed,
including paths to requests whose replies all diverge silently. -/
theorem ReachesPending.observed {rows : Fin (N+1) → Plan N m}
    {p : Plan N m} {w : Word} {tag : RequestTag} (path : ReachesPending rows p w tag) :
    (.error tag,w) ∈ (plan rows p).outcomes :=
  reaches_pending_proof path

theorem observed_at_original {t : Table K m} (c : Closed t) (h : RankedHops c.row)
    (i : Fin (K+1)) (b : Bool) {j : Fin (count K+1)} {w : Word} {tag : RequestTag}
    (entry : h.resolve (c.index (i,b)) = .jump j)
    (path : ReachesPending h.normalRows (h.normalRows j) w tag) :
    (.error tag,w) ∈ (observe (t.enter i) b).outcomes := by
  rw [observe_normalized c h i b, entry, action_jump]
  exact path.observed

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
