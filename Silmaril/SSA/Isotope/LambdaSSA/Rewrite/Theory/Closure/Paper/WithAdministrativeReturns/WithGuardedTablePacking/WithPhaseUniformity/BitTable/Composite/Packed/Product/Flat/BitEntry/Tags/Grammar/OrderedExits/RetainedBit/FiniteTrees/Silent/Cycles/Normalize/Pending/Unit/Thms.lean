module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Common
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Replay

/-! # Reflection for literal Unit rows with a silent loop

A synchronized pair of selectors has either the same ordered
return, a spin on both sides, or a pair of request rows. Pending
observations identify the opcode and query of a paired request.
Exchange cancellation then pairs its four continuations.

Number the finite relation of request pairs reached from either
public input under synchronized replies. Equality of observations
persists at each of these pairs. Its two projections send the distinguished spin to
the distinguished spin. The packed class-map law and guarded readback
give replay of both projections with the original entry selectors
and ordered outward labels.

The theorem applies to one request per Unit row. The outstanding
normalization for arbitrary retained-Bit request trees must outline
nested requests and produce these literal Unit rows after silent-hop
elimination, including when a leaf selects position zero.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N M m : Nat} {g : UnitTable N m} {h : UnitTable M m}
  {a : Bool → ResidualAction N m} {b : Bool → ResidualAction M m}

theorem spin_empty (rows : Fin (N+1) → Plan N m) (spin : rows 0 = spinPlan N m) :
    (action rows (.jump 0)).outcomes = ∅ :=
  spin_empty_proof rows spin

open Paper.WithCaseBind.BitQuery.RequestTree (Word event) in
theorem unit_request_outcomes (g : UnitTable N m) (i : Fin N) (r : Except RequestTag TwoExitPoll.Result) (w : Word) :
    (r,w) ∈ (action g.row (.jump i.succ)).outcomes ↔
      (r = .error (g.opcode i,g.query i) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (action g.row (g.reply i tag pl)).outcomes ∧
        FreeMonoid.of (event (g.opcode i) (g.query i) (tag,pl)) * tail = w :=
  unit_request_outcomes_proof g i r w

theorem UnitTable.enter_typed (g : UnitTable N m) (a : Bool → ResidualAction N m) :
    ValueBranches [Bit] (g.enter a) (Bits m) :=
  selected_unit_typed g.row a

theorem selected_map_replay (f : Fin (N+1) → Fin (M+1))
    (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    (mapRow : ∀ i, mapPlan (mapTransfer f) (rows i) = other (f i))
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (entry : ∀ q, (a q).map f = b q) :
    WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG rows a) (selectedUnitCFG other b) (Bits m) :=
  selected_map_replay_proof f rows other mapRow a b entry

theorem UnitMap.replay {f : Fin N → Fin M} (sim : UnitMap g h f)
    (entry : ∀ q, (a q).map (withSpin f) = b q) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) :=
  unit_map_replay_proof sim a b entry

theorem CommonUnit.replay (c : CommonUnit g h a b) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) :=
  (c.leftMap.replay c.leftEntry).symm.trans (c.rightMap.replay c.rightEntry)

theorem common_of_observe (same : ∀ q, observe (g.enter a) q = observe (h.enter b) q) :
    Nonempty (CommonUnit g h a b) :=
  common_of_observe_proof g h a b same

/-- The equality uses the operand-sensitive observer of the literal
regions at both public Bit constructors. -/
theorem unit_observe_eq_iff_replay :
    (∀ q, observe (g.enter a) q = observe (h.enter b) q) ↔
      WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) :=
  ⟨fun same => (common_of_observe same).elim CommonUnit.replay,
    fun eq => observe_eq_of_valid
      (WithPhaseUniformity.valid_of_eqv false eq (g.enter_typed a).hasType (h.enter_typed b).hasType)⟩

/-- Validity quantifies over the existing coherent shared-tensor,
central-unit strong Elgot Freyd models. -/
theorem unit_observe_eq_iff_valid :
    (∀ q, observe (g.enter a) q = observe (h.enter b) q) ↔
      Valid (g.enter_typed a).hasType (h.enter_typed b).hasType :=
  ⟨fun eq => WithPhaseUniformity.valid_of_eqv false (unit_observe_eq_iff_replay.1 eq) _ _, observe_eq_of_valid⟩

theorem unit_replay_iff_valid :
    WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) ↔
      Valid (g.enter_typed a).hasType (h.enter_typed b).hasType :=
  unit_observe_eq_iff_replay.symm.trans unit_observe_eq_iff_valid

/-- Transport reflection to original literal endpoints once native
Unit-row normalization is available for both of them. -/
theorem observe_eq_iff_of_unit_replay {r s : Region Instr}
    (hr : ValueBranches [Bit] r (Bits m)) (hs : ValueBranches [Bit] s (Bits m))
    (left : WithPhaseUniformity.Eqv false [Bit] r (g.enter a) (Bits m))
    (right : WithPhaseUniformity.Eqv false [Bit] s (h.enter b) (Bits m)) :
    (∀ q, observe r q = observe s q) ↔ WithPhaseUniformity.Eqv false [Bit] r s (Bits m) := by
  have vl := observe_eq_of_valid (WithPhaseUniformity.valid_of_eqv false left hr.hasType (g.enter_typed a).hasType)
  have vr := observe_eq_of_valid (WithPhaseUniformity.valid_of_eqv false right hs.hasType (h.enter_typed b).hasType)
  exact ⟨fun same => left.trans ((unit_observe_eq_iff_replay.1
    (fun q => (vl q).symm.trans ((same q).trans (vr q)))).trans right.symm),
    fun eq => observe_eq_of_valid (WithPhaseUniformity.valid_of_eqv false eq hr.hasType hs.hasType)⟩

theorem observe_eq_iff_of_unit_valid {r s : Region Instr}
    (hr : ValueBranches [Bit] r (Bits m)) (hs : ValueBranches [Bit] s (Bits m))
    (left : WithPhaseUniformity.Eqv false [Bit] r (g.enter a) (Bits m))
    (right : WithPhaseUniformity.Eqv false [Bit] s (h.enter b) (Bits m)) :
    (∀ q, observe r q = observe s q) ↔ Valid hr.hasType hs.hasType :=
  ⟨fun eq => WithPhaseUniformity.valid_of_eqv false ((observe_eq_iff_of_unit_replay hr hs left right).1 eq) _ _,
    observe_eq_of_valid⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
