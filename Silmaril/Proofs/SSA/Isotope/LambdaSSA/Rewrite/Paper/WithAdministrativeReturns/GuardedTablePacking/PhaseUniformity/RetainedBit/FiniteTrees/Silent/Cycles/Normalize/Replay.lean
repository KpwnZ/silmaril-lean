module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Replay
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Entry
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Uniformity.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Rank

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U rowArrow injectBit dropUnit tag choose)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K N m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => Obj (ResultTy m)
local notation "X" => Obj (ClassMaps.Tags U N)

@[expose] def actionPlan : ResidualAction N m → Plan N m
  | .jump j => .stop (.jump j false)
  | .exit e b => .stop (.exit e b)

@[expose] noncomputable def actionArrow (a : ResidualAction N m) : Obj U ⟶ Y ⨿ X :=
  rowArrow (rowsTree (actionPlan a))

theorem action_jump (j : Fin (N+1)) :
    actionArrow (m := m) (.jump j) = dropUnit ≫ posTag j ≫ coprod.inr :=
  jump_row j false

theorem action_exit (e : Fin m) (b : Bool) :
    actionArrow (N := N) (.exit e b) = choose b ≫ tag (fun _ : Fin m => Bit) e ≫ coprod.inl :=
  exit_row e b

private theorem action_ignores_unit (a : ResidualAction N m) :
    dropUnit ≫ actionArrow a = actionArrow a :=
  ignores_unit _

private noncomputable def chaseStep {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) : X ⟶ Y ⨿ X :=
  ClassMaps.packedDesc (fun i => actionArrow (h.resolve i))

private noncomputable def cut (rows : Fin (N+1) → Plan N m) : X ⟶ (Y ⨿ X) ⨿ X :=
  ClassMaps.packedDesc fun i =>
    if i = 0 then rowArrow (rowsTree (rows i)) ≫ coprod.inl
    else match rows i with
    | .stop (.jump j _) => dropUnit ≫ posTag j ≫ coprod.inr
    | p => rowArrow (rowsTree p) ≫ coprod.inl

private theorem cut_at (rows : Fin (N+1) → Plan N m) (i : Fin (N+1)) :
    posTag i ≫ cut rows =
      if i = 0 then rowArrow (rowsTree (rows i)) ≫ coprod.inl
      else match rows i with
      | .stop (.jump j _) => dropUnit ≫ posTag j ≫ coprod.inr
      | p => rowArrow (rowsTree p) ≫ coprod.inl :=
  ClassMaps.packedDesc_at _ _

private theorem cut_merge (rows : Fin (N+1) → Plan N m) :
    cut rows ≫ coprod.desc (𝟙 (Y ⨿ X)) coprod.inr = unitStep rows := by
  apply ClassMaps.packed_ext
  intro i
  rw [← Category.assoc, cut_at, unit_at]
  by_cases hz : i = 0
  · simp [hz]
  simp only [hz, ite_false]
  cases hi : rows i with
  | ask op q a b c d => simp
  | stop a => cases a <;> simp [jump_row]

private theorem solve_cut {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) (i : Fin (N+1)) :
    posTag i ≫ iterate (cut rows) = actionArrow (h.resolve i) ≫ coprod.desc coprod.inl (unitStep rows) := by
  induction i using (measure h.rank).wf.induction with
  | h i ih =>
    have unfoldAt : posTag i ≫ iterate (cut rows) =
      (posTag i ≫ cut rows) ≫ coprod.desc (𝟙 _) (iterate (cut rows)) := by
      conv_lhs => rw [iterate_fixpoint, ← Category.assoc]
    rw [unfoldAt, cut_at]
    by_cases hz : i = 0
    · subst i
      rw [RankedHops.resolve, dite_eq_left rfl, ite_eq_left rfl]
      simp only [Category.assoc, coprod.inl_desc, Category.comp_id, action_jump, coprod.inr_desc, unit_at]
      exact (ignores_unit _).symm
    rw [RankedHops.resolve, dite_eq_right hz, ite_eq_right hz]
    cases hi : rows i with
    | ask op q a b c d =>
      simp only [action_jump, Category.assoc, coprod.inl_desc, coprod.inr_desc, Category.comp_id]
      rw [unit_at, hi]
      exact (ignores_unit _).symm
    | stop a =>
      cases a with
      | exit e b =>
        simp only [action_exit, exit_row, Category.assoc, coprod.inl_desc, Category.comp_id]
      | jump j b =>
        simp only [Category.assoc, coprod.inr_desc]
        rw [ih j (h.falls i j b hz hi)]
        simpa only [Category.assoc] using congrArg (· ≫ coprod.desc coprod.inl (unitStep rows))
          (action_ignores_unit (h.resolve j))

private theorem cut_factor {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    iterate (cut rows) = chaseStep h ≫ coprod.desc coprod.inl (unitStep rows) := by
  apply ClassMaps.packed_ext
  intro i
  rw [← Category.assoc, chaseStep, ClassMaps.packedDesc_at]
  exact solve_cut h i

private theorem redirect_plan {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) (p : Plan N m) :
    rowArrow (rowsTree p) ≫ coprod.desc coprod.inl (chaseStep h) =
      rowArrow (rowsTree (mapPlan h.redirect p)) := by
  induction p with
  | stop a =>
    cases a with
    | exit e b =>
      simp only [mapPlan, RankedHops.redirect, exit_row, Category.assoc, coprod.inl_desc]
    | jump j b =>
      simp only [jump_row, Category.assoc, coprod.inr_desc]
      rw [chaseStep, ClassMaps.packedDesc_at, action_ignores_unit]
      cases eq : h.resolve j <;> simp [actionArrow, actionPlan, mapPlan, RankedHops.redirect, eq]
  | ask op q a b c d ha hb hc hd =>
    simp only [mapPlan, tree_ask, call_comp, ha, hb, hc, hd]

private theorem redirect_step {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    unitStep rows ≫ coprod.desc coprod.inl (chaseStep h) = unitStep h.normalRows := by
  apply ClassMaps.packed_ext
  intro i
  rw [← Category.assoc, unit_at, unit_at]
  exact redirect_plan h (rows i)

theorem ranked_entered {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) (i : Fin (N+1)) :
    posTag i ≫ iterate (unitStep rows) =
      actionArrow (h.resolve i) ≫ coprod.desc (𝟙 Y) (iterate (unitStep h.normalRows)) := by
  have law := iterate_codiagonal (cut rows)
  rw [cut_merge, cut_factor, iterate_dinaturality, redirect_step] at law
  rw [← law, ← Category.assoc, chaseStep, ClassMaps.packedDesc_at]

theorem selectedBlocks_typed (rows : Fin (N+1) → Plan N m) (i : Fin (N+1)) :
    ValueBranches [U,Bit] (unitBlock (rows i)) (Units (N+1) ++ Bits m) :=
  row_written (rows i) ▸ (rowsTree (rows i)).written_typed

@[expose] noncomputable def readSelected (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :=
  SplitReplay.unitsReadbackFor (selectedEntry_typed a) (selectedBlocks_typed rows)

theorem select_entered (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (b : Bool) :
    injectBit b ≫ ofRegion (readSelected rows a).property =
      actionArrow (a b) ≫ coprod.desc (𝟙 Y) (iterate (unitStep rows)) := by
  unfold readSelected
  rw [literal_units_selected a (fun j => rowsTree (rows j)) (selectedBlocks_typed rows)
    (fun j => row_written (rows j))]
  cases a b with
  | exit e v => simp only [action_exit, Category.assoc, coprod.inl_desc, Category.comp_id]
  | jump j => simp only [action_jump, Category.assoc, coprod.inr_desc]

theorem selected_unit_typed_proof (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :
    ValueBranches [Bit] (selectedUnitCFG rows a) (Bits m) :=
  .cfg (fun _ => U) (selectedEntry_typed a) (selectedBlocks_typed rows)

theorem retract_selected_packing (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :
    WithGuardedTablePacking.Eqv false [Bit] (selectedUnitCFG rows a)
      ((readSelected rows a).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
  WithGuardedTablePacking.retraction false (fun _ => U) (selectedEntry_typed a) (selectedBlocks_typed rows)

theorem retract_selected (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :
    WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG rows a)
      ((readSelected rows a).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
  WithPhaseUniformity.ofTablePacking false (retract_selected_packing rows a)

theorem normalize_unit_replay_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (entry : Bool → Fin (N+1)) :
    WithPhaseUniformity.Eqv false [Bit] (unitCFG rows entry) (h.normalized entry) (Bits m) := by
  let a := h.resolve ∘ entry
  have he : ofRegion (unitReadback rows entry).property = ofRegion (readSelected h.normalRows a).property := by
    apply SplitReplay.bit_ext
    intro b
    rw [unit_entered, select_entered]
    exact ranked_entered h (entry b)
  have lifted := congrArg (fun f => (WithPhaseUniformity.projection (τ := Ty Empty) (Φ := Instr) false).map f) he
  exact (retract_unit rows entry).trans ((readbacks_eqv _ _ lifted).trans (retract_selected h.normalRows a).symm)

theorem exists_normalization_proof (t : Table K m) :
    ∃ (c : Closed t) (h : RankedHops c.row),
      (∀ s, c.marked s = true ↔ t.Diverges s) ∧
      ∀ i, WithPhaseUniformity.Eqv false [Bit] (t.enter i)
        (h.normalized (fun b => c.index (i,b))) (Bits m) := by
  obtain ⟨c, marks⟩ := t.all_divergent_closed
  let h := ranked_closed_proof c marks
  exact ⟨c,h,marks,fun i =>
    (c.collapse_replay i).trans (normalize_unit_replay_proof h (fun b => c.index (i,b)))⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
