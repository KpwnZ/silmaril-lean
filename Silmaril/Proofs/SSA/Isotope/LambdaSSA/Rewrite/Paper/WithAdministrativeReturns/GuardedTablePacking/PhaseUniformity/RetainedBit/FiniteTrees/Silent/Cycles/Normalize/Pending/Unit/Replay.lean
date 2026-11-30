module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Replay
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClassMaps.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U rowArrow dropUnit injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {N M m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => Obj (ResultTy m)
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := Instr) false

private theorem plan_square (f : Fin (N+1) → Fin (M+1)) (p : Plan N m) :
    rowArrow (rowsTree p) ≫ coprod.map (𝟙 Y) (ClassMaps.packedMap (X := U) f) =
      rowArrow (rowsTree (mapPlan (mapTransfer f) p)) := by
  induction p with
  | stop a =>
    cases a with
    | exit e b =>
      simp only [mapPlan, mapTransfer, exit_row, Category.assoc, coprod.inl_map, Category.id_comp]
    | jump j b =>
      simp only [mapPlan, mapTransfer, jump_row, Category.assoc, coprod.inr_map]
      rw [← Category.assoc (posTag j), ClassMaps.packedMap_at]
  | ask op q a b c d ha hb hc hd =>
    simp only [mapPlan, tree_ask, call_comp, ha, hb, hc, hd]

private theorem dispatcher_square (f : Fin (N+1) → Fin (M+1))
    (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    (mapRow : ∀ i, mapPlan (mapTransfer f) (rows i) = other (f i)) :
    unitStep rows ≫ coprod.map (𝟙 Y) (ClassMaps.packedMap (X := U) f) =
      ClassMaps.packedMap (X := U) f ≫ unitStep other := by
  apply ClassMaps.packed_ext
  intro j
  rw [← Category.assoc, ← Category.assoc, unit_at, ClassMaps.packedMap_at, unit_at,
    plan_square, mapRow]

theorem selected_map_replay_proof (f : Fin (N+1) → Fin (M+1))
    (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    (mapRow : ∀ i, mapPlan (mapTransfer f) (rows i) = other (f i))
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (entry : ∀ q, (a q).map f = b q) :
    WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG rows a) (selectedUnitCFG other b) (Bits m) := by
  have square := dispatcher_square f rows other mapRow
  have read : (Proj).map (ofRegion (readSelected rows a).property) =
      (Proj).map (ofRegion (readSelected other b).property) := by
    apply lifted_entry_ext
    intro q
    rw [select_entered, select_entered, ← entry q]
    cases a q with
    | exit e v =>
      simp only [Cycles.action_exit, ResidualAction.map, Category.assoc, coprod.inl_desc, Category.comp_id]
    | jump j =>
      simp only [Cycles.action_jump, ResidualAction.map, Category.assoc, coprod.inr_desc]
      have entered := projected_enter f square j
      simp only [Functor.map_comp] at entered ⊢
      rw [entered]
  exact (retract_selected rows a).trans ((readbacks_eqv _ _ read).trans (retract_selected other b).symm)

private theorem transfer_map (f : Fin (N+1) → Fin (M+1)) (a : ResidualAction N m) :
    mapTransfer f (ResidualAction.toTransfer a) = ResidualAction.toTransfer (a.map f) := by
  cases a <;> rfl

private theorem withSpin_succ (f : Fin N → Fin M) (i : Fin N) :
    withSpin f i.succ = (f i).succ := rfl

theorem unit_map_replay_proof {g : UnitTable N m} {h : UnitTable M m} {f : Fin N → Fin M}
    (sim : UnitMap g h f) (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (entry : ∀ q, (a q).map (withSpin f) = b q) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) := by
  apply selected_map_replay_proof (withSpin f) g.row h.row _ a b entry
  intro j
  induction j using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [withSpin_succ, UnitTable.row, Fin.cases_succ, UnitTable.requestRow,
      mapPlan, transfer_map, sim.opcode i, sim.query i, sim.reply]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
