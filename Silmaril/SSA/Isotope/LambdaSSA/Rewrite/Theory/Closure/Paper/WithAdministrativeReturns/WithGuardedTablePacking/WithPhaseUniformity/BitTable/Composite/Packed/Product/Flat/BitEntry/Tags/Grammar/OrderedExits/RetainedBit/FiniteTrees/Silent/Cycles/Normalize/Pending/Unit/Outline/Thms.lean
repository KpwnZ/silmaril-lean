module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Trim.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Replay
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Normalize

/-! # Literal normalization and reflection with silent divergence

Allocate Unit rows for the proper request subtrees, retaining the
original positions in the base block. A transfer from a worker
leaves its auxiliary iteration and goes to a base row or ordered
exit. Structural unfolding solves the worker block, and exact-sum
block elimination recovers the original loop at both public
selectors. The canonical spin is a base row throughout.

After ranked silent-hop elimination, the reachable targets of the
flat selector and reply actions are requests, ordered returns, and
the distinguished spin. Packed class-map uniformity justifies the
inclusion of these rows into the larger allocation, removing the
unused forwarding rows and the dummy worker. The resulting replay
is between the literal regions with their ordered outward interface.

The operand-sensitive observer of the written retained-Bit tables
then reflects into native replay and validity, including tables
with infinite silent paths.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L N m : Nat}

/-- Native outlining keeps every base slot and numbers the proper
requests separately, before pruning the unused terminal slots. -/
theorem outline_replay (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :
    WithGuardedTablePacking.Eqv false [Bit] (selectedUnitCFG rows a) (selected rows a) (Bits m) :=
  outline_proof rows a

/-- Read either compact public selector back at its exact flat position. -/
theorem compact_select_map (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (b : Bool)
    (entry : Safe rows (.stop (ResidualAction.toTransfer (a b)))) :
    ((compact rows a).select b).map (Trim.place (flat rows)) = (a b).map (baseTag rows) :=
  compact_select_map_proof rows a b entry

theorem safe_unit_replay (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m)
    (spin : rows 0 = spinPlan N m) (safe : ∀ j, Safe rows (rows j))
    (entry : ∀ b, Safe rows (.stop (ResidualAction.toTransfer (a b)))) :
    ∃ (k : Nat) (g : UnitTable k m) (b : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG rows a) (g.enter b) (Bits m) :=
  safe_outline_proof rows a spin safe entry

theorem ranked_unit_replay {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (entry : Bool → Fin (N+1)) :
    ∃ (k : Nat) (g : UnitTable k m) (a : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (h.normalized entry) (g.enter a) (Bits m) :=
  ranked_outline_proof h entry

/-- The executable compiler replays the written CFG at the selected header. -/
theorem compile_replay (t : Table K m) (i : Fin (K+1)) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i)
      (compile t i).enter (Bits m) :=
  compile_replay_proof t i

/-- Every finite positional retained-Bit table has a native literal
Unit presentation at any selected header. -/
theorem entered_unit_replay (t : Table K m) (i : Fin (K+1)) :
    ∃ (k : Nat) (g : UnitTable k m) (a : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (t.enter i) (g.enter a) (Bits m) :=
  original_outline_proof t i

theorem entered_observe_eq_iff_replay (t : Table K m) (u : Table L m)
    (i : Fin (K+1)) (j : Fin (L+1)) :
    (∀ b, observe (t.enter i) b = observe (u.enter j) b) ↔
      WithPhaseUniformity.Eqv false [Bit] (t.enter i) (u.enter j) (Bits m) := by
  obtain ⟨_,_,_,left⟩ := entered_unit_replay t i
  obtain ⟨_,_,_,right⟩ := entered_unit_replay u j
  exact observe_eq_iff_of_unit_replay (t.enter_typed i) (u.enter_typed j) left right

/-- Validity is in the existing coherent shared-tensor, central-unit
strong Elgot Freyd models. -/
theorem entered_observe_eq_iff_valid (t : Table K m) (u : Table L m)
    (i : Fin (K+1)) (j : Fin (L+1)) :
    (∀ b, observe (t.enter i) b = observe (u.enter j) b) ↔
      Valid (t.enter_typed i).hasType (u.enter_typed j).hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false ((entered_observe_eq_iff_replay t u i j).1 h) _ _,
    observe_eq_of_valid⟩

theorem source_observe_eq_iff_replay (t : Table K m) (u : Table L m) :
    (∀ b, observe t.source b = observe u.source b) ↔ WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  entered_observe_eq_iff_replay t u t.start u.start

theorem source_observe_eq_iff_valid (t : Table K m) (u : Table L m) :
    (∀ b, observe t.source b = observe u.source b) ↔ Valid t.source_typed.hasType u.source_typed.hasType :=
  entered_observe_eq_iff_valid t u t.start u.start

theorem source_replay_iff_valid (t : Table K m) (u : Table L m) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  (source_observe_eq_iff_replay t u).symm.trans (source_observe_eq_iff_valid t u)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline
