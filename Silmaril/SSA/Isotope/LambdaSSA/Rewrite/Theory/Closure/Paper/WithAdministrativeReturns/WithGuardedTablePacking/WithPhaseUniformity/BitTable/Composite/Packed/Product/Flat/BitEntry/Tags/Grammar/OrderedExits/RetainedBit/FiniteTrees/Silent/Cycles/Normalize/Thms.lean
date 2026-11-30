module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Rank
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Replay
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Observe
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.QuerySeparation

/-! # Literal normalization of mixed silent paths

Closed silent components collapse to a spin. The distance to the
first request or ordered return ranks the remaining silent hops.
Cutting those transfers as a separate inner iteration and rotating
the resulting alternating loop redirects both seeds and request
leaves to their exact endpoints. The outward labels keep their
positions and Bit payloads. Request trees keep their written depth.

The original observation distinguishes spin, immediate ordered
return, and a request with its pending opcode. A completed exchange
can be cancelled to inspect the selected continuation. Any such
exchange reveals the query. When all reply continuations spin, the
request has only the pending outcome and its query can vary while
the original prefix observation stays equal. The supported model
class can still distinguish the queries.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Atoms Result encodeBit encodeAnswer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K L N M m : Nat}

noncomputable def Closed.ranked {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) : RankedHops c.row :=
  ranked_closed_proof c marks

theorem Closed.distance_rank_falls {t : Table K m} (c : Closed t)
    (exactMark : ∀ s, c.marked s = true ↔ t.Diverges s)
    (d : State K → Nat)
    (falls : ∀ s v, ¬t.Diverges s → t.silentStep s = .inr v → d v < d s)
    (i j : Fin (count K+1)) (b : Bool) (hne : i ≠ 0)
    (edge : c.row i = .stop (.jump j b)) :
    distanceRank d j <
      distanceRank d i :=
  distance_rank_falls_proof c exactMark d falls i j b hne edge

theorem Closed.ranked_at_zero {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) :
    (c.ranked marks).rank 0 = 0 :=
  ranked_at_zero_proof c marks

theorem Closed.ranked_at_landing {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) (s : State K) {n : Nat} {l : Landing K m}
    (before : ∀ j < n, ∃ v, t.silentStep (t.orbit s j) = .inr v)
    (hits : t.silentStep (t.orbit s n) = .inl l) :
    (c.ranked marks).rank (residualIndex s).succ = n+1 :=
  ranked_at_landing_proof c marks s before hits

theorem Closed.ranked_at_divergence {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) (s : State K) (runs : t.Diverges s) :
    (c.ranked marks).rank (residualIndex s).succ = 1 :=
  ranked_at_divergence_proof c marks s runs

theorem RankedHops.resolve_zero {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    h.resolve 0 = .jump 0 :=
  resolve_zero_proof h

theorem RankedHops.resolve_ask {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) {op q : Bool} {a b c d : Plan N m}
    (row : rows i = .ask op q a b c d) : h.resolve i = .jump i :=
  resolve_ask_proof h nz row

theorem RankedHops.resolve_exit {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) {e : Fin m} {b : Bool}
    (row : rows i = .stop (.exit e b)) : h.resolve i = .exit e b :=
  resolve_exit_proof h nz row

theorem RankedHops.resolve_hop {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) {j : Fin (N+1)} {b : Bool}
    (row : rows i = .stop (.jump j b)) : h.resolve i = h.resolve j :=
  resolve_hop_proof h nz row

theorem RankedHops.resolve_jump {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i j : Fin (N+1)} (e : h.resolve i = .jump j) :
    j = 0 ∨ ∃ op q a b c d, h.normalRows j = .ask op q a b c d := by
  rcases resolved_jump_proof h e with hz | ⟨op,q,a,b,c,d,req⟩
  · exact Or.inl hz
  · simp only [RankedHops.normalRows, Function.comp_apply, req, mapPlan]
    exact Or.inr ⟨_,_,_,_,_,_,rfl⟩

theorem RankedHops.normalRows_spin {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    h.normalRows 0 = spinPlan N m := by
  simp only [RankedHops.normalRows, Function.comp_apply, h.spin, spinPlan, mapPlan, RankedHops.redirect,
    h.resolve_zero]

theorem selected_unit_typed (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :
    ValueBranches [Bit] (selectedUnitCFG rows a) (Bits m) :=
  selected_unit_typed_proof rows a

theorem RankedHops.normalize_replay {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (entry : Bool → Fin (N+1)) :
    WithPhaseUniformity.Eqv false [Bit] (unitCFG rows entry) (h.normalized entry) (Bits m) :=
  normalize_unit_replay_proof h entry

theorem Closed.normalize_replay {t : Table K m} (c : Closed t) (h : RankedHops c.row)
    (i : Fin (K+1)) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i) (h.normalized (fun b => c.index (i,b))) (Bits m) :=
  (c.collapse_replay i).trans (h.normalize_replay (fun b => c.index (i,b)))

/-- Every original table admits this literal normal form, with one
common choice of closed component and rank for every entry. -/
theorem Table.exists_normalization (t : Table K m) :
    ∃ (c : Closed t) (h : RankedHops c.row),
      (∀ s, c.marked s = true ↔ t.Diverges s) ∧
      ∀ i, WithPhaseUniformity.Eqv false [Bit] (t.enter i)
        (h.normalized (fun b => c.index (i,b))) (Bits m) :=
  exists_normalization_proof t

/-- Validity uses the existing coherent shared-tensor, central-unit
strong Elgot Freyd models. -/
theorem Closed.normalize_valid {t : Table K m} (c : Closed t) (h : RankedHops c.row) (i : Fin (K+1)) :
    Valid (t.enter_typed i).hasType
      (selected_unit_typed h.normalRows (fun b => h.resolve (c.index (i,b)))).hasType :=
  WithPhaseUniformity.valid_of_eqv false (c.normalize_replay h i) _ _

/-- Parameterized semantics of the exact selected Unit CFG. The raw
primitive agrees with the typed request at each constructor query. -/
theorem selected_unit_eval_with {F : Type → Type _} [Monad F] [LawfulMonad F]
    [Silmaril.Elgot.Iterate F] [Silmaril.Elgot.LawfulElgotMonad F]
    (request : Bool → value Bit → F (value Answer))
    (raw : Semantics.Erasure.Primitive F Instr (Sigma Atoms))
    (badTerm : F (Value (Sigma Atoms))) (badRegion : F Result)
    (compat : ∀ op q, raw (.ask op) (encodeBit (bit q)) =
      request op (bit q) >>= pure ∘ encodeAnswer)
    (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (b : Bool) :
    Semantics.Erasure.region badTerm badRegion raw
      (Semantics.extend (fun _ => .unit) (encodeBit (bit b))) (selectedUnitCFG rows a) =
      Sum.elim pure (Silmaril.Elgot.iter (planStepWith request ∘ rows)) (actionResult (a b)) :=
  selected_eval_with request raw badTerm badRegion compat rows a b

theorem selected_unit_prefix (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (b : Bool) :
    prefixObserve (selectedUnitCFG rows a) b = actionPrefix rows (a b) :=
  selected_unit_prefix_proof rows a b

theorem Closed.normalize_prefix {t : Table K m} (c : Closed t) (h : RankedHops c.row)
    (i : Fin (K+1)) (b : Bool) :
    prefixObserve (t.enter i) b = actionPrefix h.normalRows (h.resolve (c.index (i,b))) :=
  (prefix_eq_of_valid (c.normalize_valid h i) b).trans (selected_unit_prefix _ _ b)

theorem action_exit_empty (rows : Fin (N+1) → Plan N m) (e : Fin m) (b : Bool) (r : Except Bool Result) :
    (r, (1 : Word)) ∈ (actionPrefix rows (.exit e b)).outcomes ↔
      r = .ok (e.val, encodeBit (bit b)) :=
  action_exit_empty_proof rows e b r

theorem action_spin_empty (rows : Fin (N+1) → Plan N m) (h : rows 0 = spinPlan N m) :
    (actionPrefix rows (.jump 0)).outcomes = ∅ :=
  action_spin_empty_proof rows h

theorem action_jump_prefix (rows : Fin (N+1) → Plan N m) (j : Fin (N+1)) :
    actionPrefix rows (.jump j) = planPrefix rows (rows j) :=
  action_jump_prefix_proof rows j

theorem plan_stop_prefix (rows : Fin (N+1) → Plan N m) (a : Transfer N m) :
    planPrefix rows (.stop a) = actionPrefix rows (unitAction a) :=
  plan_stop_prefix_proof rows a

theorem plan_request_empty (rows : Fin (N+1) → Plan N m)
    (op q : Bool) (a b c d : Plan N m) (r : Except Bool Result) :
    (r, (1 : Word)) ∈ (planPrefix rows (.ask op q a b c d)).outcomes ↔ r = .error op :=
  plan_request_empty_proof rows op q a b c d r

/-- Once an exchange is observed, it selects the exact tag and
payload branch. The same three observation lemmas apply there. -/
theorem request_reply (rows : Fin (N+1) → Plan N m)
    (op q : Bool) (a b c d : Plan N m) (tag pl : Bool) (r : Except Bool Result) (w : Word) :
    (r, FreeMonoid.of (event op q (tag,pl)) * w) ∈ (planPrefix rows (.ask op q a b c d)).outcomes ↔
      (r,w) ∈ (planPrefix rows (if tag then (if pl then d else c) else if pl then b else a)).outcomes :=
  request_reply_proof rows op q a b c d tag pl r w

/-- A single observable reply suffices to recover the query from
equal original prefix observations of the two requests. -/
theorem query_eq_of_visible_reply {M : Nat} (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    {op q op' q' : Bool} {a b c d : Plan N m} {a' b' c' d' : Plan M m}
    (same : planPrefix rows (.ask op q a b c d) = planPrefix other (.ask op' q' a' b' c' d'))
    (tag pl : Bool) (r : Except Bool Result) (w : Word)
    (seen : (r,w) ∈ (planPrefix rows (if tag then (if pl then d else c) else if pl then b else a)).outcomes) :
    q = q' :=
  query_eq_of_visible_reply_proof rows other same tag pl r w seen

theorem request_before_spin (rows : Fin (N+1) → Plan N m) (spin : rows 0 = spinPlan N m)
    (op q : Bool) :
    (planPrefix rows (.ask op q (spinPlan N m) (spinPlan N m) (spinPlan N m) (spinPlan N m))).outcomes =
      {(.error op, (1 : Word))} :=
  request_before_spin_proof rows spin op q

/-- Two different first query Bits are distinguished in the same
validity class by interpreting instruction calls as tagged exceptions.
This test uses a different instruction interpretation while
`prefixObserve` keeps its original meaning. -/
theorem unit_different_query_not_valid
    (rows : Fin (N+1) → Plan N m) (left : Bool → Fin (N+1))
    (other : Fin (M+1) → Plan M m) (right : Bool → Fin (M+1)) (b : Bool)
    {op q op' q' : Bool} {a c d e : Plan N m} {a' c' d' e' : Plan M m}
    (ask : rows (left b) = .ask op q a c d e) (ask' : other (right b) = .ask op' q' a' c' d' e')
    (neq : q ≠ q') :
    ¬ Valid (unit_cfg_typed rows left).hasType (unit_cfg_typed other right).hasType :=
  different_query_not_valid_proof rows left other right b ask ask' neq

theorem Closed.different_query_not_valid {t : Table K m} {u : Table L m}
    (c : Closed t) (d : Closed u) (i : Fin (K+1)) (j : Fin (L+1)) (b : Bool)
    {op q op' q' : Bool} {ff ft tf tt : Plan (count K) m} {ff' ft' tf' tt' : Plan (count L) m}
    (ask : c.row (c.index (i,b)) = .ask op q ff ft tf tt)
    (ask' : d.row (d.index (j,b)) = .ask op' q' ff' ft' tf' tt') (neq : q ≠ q') :
    ¬ Valid (t.enter_typed i).hasType (u.enter_typed j).hasType :=
  different_query_closed_proof c d i j b ask ask' neq

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
