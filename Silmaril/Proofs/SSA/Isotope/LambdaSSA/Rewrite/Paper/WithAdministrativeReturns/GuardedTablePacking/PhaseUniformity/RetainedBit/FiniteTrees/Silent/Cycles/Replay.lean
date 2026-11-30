module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Blocks
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Classes.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U rowArrow tag choose unitTag dropUnit injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K N M m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "StateObj" n => Obj (ClassMaps.Tags U n)
local notation "Q" => WithPhaseUniformity.Step (τ := Ty Empty) (Φ := Instr) false
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := Instr) false

private abbrev rowsTree (p : Plan N m) : SplitReplay.Tree (Units (N+1)) m U :=
  p.tree (unitEdge ∘ unitAction)

private theorem leaf_written (a : ResidualAction N m) : (unitEdge a).written = a.render := by
  cases a <;> simp [unitEdge, ResidualAction.render, SplitReplay.Edge.written, SplitReplay.Payload.term, Units]

private theorem row_written (p : Plan N m) : (rowsTree p).written = unitBlock p := by
  induction p with
  | stop a =>
    simpa only [Plan.tree, SplitReplay.Tree.written, SplitReplay.Tree.render, Function.comp_apply, unitBlock]
      using leaf_written (unitAction a)
  | ask op q a b c d ha hb hc hd =>
    simp only [Plan.tree, unitBlock, SplitReplay.Tree.written, SplitReplay.Tree.render, SplitReplay.render_constant]
    rw [← ha, ← hb, ← hc, ← hd]
    rfl

theorem unit_cfg_typed_proof (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) :
    ValueBranches [Bit] (unitCFG rows entry) (Bits m) :=
  .cfg (fun _ => U) (residualEntry_typed entry) (fun j => row_written (rows j) ▸ (rowsTree (rows j)).written_typed)

private theorem jump_row (j : Fin (N+1)) (b : Bool) :
    rowArrow (rowsTree (.stop (.jump j b) : Plan N m)) =
      dropUnit ≫ posTag j ≫ coprod.inr :=
  SplitReplay.next_arrow (ClassMaps.atPos (X := U) j) .unit

private theorem exit_row (e : Fin m) (b : Bool) :
    rowArrow (rowsTree (.stop (.exit e b) : Plan N m)) =
      choose b ≫ tag (fun _ : Fin m => Bit) e ≫ coprod.inl :=
  SplitReplay.out_arrow e b

private theorem ignores_unit (p : Plan N m) :
    dropUnit ≫ rowArrow (rowsTree p) = rowArrow (rowsTree p) := by
  cases p with
  | stop a =>
    cases a with
    | exit e b =>
      rw [exit_row, SplitReplay.choose_eq]
      simp only [← Category.assoc, SplitReplay.dropUnit_idem]
    | jump j b =>
      rw [jump_row, ← Category.assoc dropUnit dropUnit, SplitReplay.dropUnit_idem]
  | ask op q a b c d => exact SplitReplay.ask_ignores_unit _ _ _ _

private noncomputable abbrev unitStep (rows : Fin (N+1) → Plan N m) :
    (StateObj N) ⟶ Obj Y ⨿ (StateObj N) :=
  SplitReplay.unitsStep (fun j => rowsTree (rows j))

private theorem unit_at (rows : Fin (N+1) → Plan N m) (j : Fin (N+1)) :
    posTag j ≫ unitStep rows = rowArrow (rowsTree (rows j)) :=
  SplitReplay.free_at (fun _ => U) _ j

private theorem plan_square {t : Table K m} (c : Closed t) (p : Plan K m) :
    rowArrow (unitTree p) ≫ coprod.map (𝟙 (Obj Y))
      (ClassMaps.packedMap (X := U) (c.index ∘ residualState)) =
      rowArrow (rowsTree (mapPlan c.map p)) := by
  induction p with
  | stop a =>
    cases a with
    | exit e b =>
      have lhs : rowArrow (unitTree (.stop (.exit e b) : Plan K m)) =
        choose b ≫ tag (fun _ : Fin m => Bit) e ≫ coprod.inl := SplitReplay.out_arrow e b
      rw [lhs]
      simp only [mapPlan, Closed.map, exit_row, Category.assoc, coprod.inl_map, Category.id_comp]
    | jump i b =>
      have lhs : rowArrow (unitTree (.stop (.jump i b) : Plan K m)) =
          dropUnit ≫ unitTag (i,b) ≫ coprod.inr :=
        SplitReplay.next_arrow (ClassMaps.atPos (X := U) (residualIndex (K := K) (i,b))) .unit
      rw [lhs]
      simp only [mapPlan, Closed.map, jump_row, Category.assoc, coprod.inr_map]
      rw [← Category.assoc (unitTag (i,b)), ClassMaps.packedMap_at, Function.comp_apply, residualState_index]
  | ask op q a b c' d ha hb hc hd =>
    simp only [mapPlan, tree_ask, call_comp, ha, hb, hc, hd]

private theorem silent_plan (t : Table K m) {s v : State K} (h : t.silentStep s = .inr v) :
    t.plan s = .stop (.jump v.1 v.2) := by
  unfold Table.silentStep at h
  generalize eq : t.plan s = p at h ⊢
  cases p with
  | ask op q a b c d => cases h
  | stop a =>
    cases a with
    | exit e b => cases h
    | jump j b => cases h; rfl

private theorem closed_square {t : Table K m} (c : Closed t) :
    programsUnitStep t.program ≫ coprod.map (𝟙 (Obj Y)) (ClassMaps.packedMap (X := U) (c.index ∘ residualState)) =
      ClassMaps.packedMap (X := U) (c.index ∘ residualState) ≫ unitStep c.row := by
  apply ClassMaps.packed_ext
  intro j
  have source : posTag j ≫ programsUnitStep t.program = rowArrow (unitTree (t.plan (residualState j))) :=
    SplitReplay.free_at (fun _ => U) _ j
  rw [← Category.assoc, source, plan_square, ← Category.assoc, ClassMaps.packedMap_at, unit_at]
  cases same : c.marked (residualState j)
  · simp only [Function.comp_apply, Closed.index, same, Bool.false_eq_true, ite_false, Closed.row,
      Fin.cases_succ, residualIndex_state]
  · obtain ⟨v,hv,marked⟩ := c.closed (residualState j) same
    simp only [silent_plan t hv, Function.comp_apply, mapPlan, Closed.map, Closed.index, marked, same, ite_true,
      Closed.row, Fin.cases_zero, spinPlan]

private theorem projected_enter {g : (StateObj N) ⟶ Obj Y ⨿ (StateObj N)}
    {h : (StateObj M) ⟶ Obj Y ⨿ (StateObj M)}
    (f : Fin (N+1) → Fin (M+1))
    (square : g ≫ coprod.map (𝟙 _) (ClassMaps.packedMap (X := U) f) = ClassMaps.packedMap (X := U) f ≫ h)
    (i : Fin (N+1)) :
    (Proj).map (posTag i ≫ iterate g) = (Proj).map (posTag (f i) ≫ iterate h) := by
  rw [(Proj).map_comp, ClassMaps.packedMap_uniform f _ _ square, ← (Proj).map_comp,
    ← Category.assoc, ClassMaps.packedMap_at]

private noncomputable def unitReadback (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) :=
  SplitReplay.unitsReadback entry (fun j => row_written (rows j) ▸ (rowsTree (rows j)).written_typed)

private theorem unit_entered (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) (b : Bool) :
    injectBit b ≫ ofRegion (unitReadback rows entry).property = posTag (entry b) ≫ iterate (unitStep rows) := by
  apply SplitReplay.literal_units_entry entry (fun j => rowsTree (rows j)) _ (fun j => row_written (rows j))
  change dropUnit ≫ posTag (entry b) ≫ unitStep rows = posTag (entry b) ≫ unitStep rows
  rw [unit_at]
  exact ignores_unit _

private theorem readbacks_eqv {r s : Region Instr} (hr : ValueBranches [Bit] r [ResultTy m])
    (hs : ValueBranches [Bit] s [ResultTy m])
    (h : (Proj).map (ofRegion hr) = (Proj).map (ofRegion hs)) :
    WithPhaseUniformity.Eqv false [Bit] (r.lsubst (fun _ => unpackExits (Bits m)))
      (s.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
  ((Paper.Extension.Singleton.ofRegion_eq_iff Q hr hs).1 h).lsubstPost hr hs
    (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType)

private theorem retract_unit (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) :
    WithPhaseUniformity.Eqv false [Bit] (unitCFG rows entry)
      ((unitReadback rows entry).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
  WithPhaseUniformity.ofTablePacking false (WithGuardedTablePacking.retraction false (fun _ => U)
    (residualEntry_typed (m := m) entry) (fun j => row_written (rows j) ▸ (rowsTree (rows j)).written_typed))

theorem collapse_replay_proof {t : Table K m} (c : Closed t) (i : Fin (K+1)) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i) (c.collapsed i) (Bits m) := by
  let rows := fun j => programTree (t.program j)
  let hb := fun j => (rows j).written_typed (Γ := [Bit])
  let source := SplitReplay.bitsReadback i hb
  let entry (b : Bool) := c.index (i,b)
  let target := unitReadback c.row entry
  have rolled := iterate_uniformity_iso (SplitReplay.iso K) (programsBitStep t.program)
  change iterate (programsBitStep t.program) = SplitReplay.regroup K ≫
    iterate (SplitReplay.ungroup K ≫ programsBitStep t.program ≫ coprod.map (𝟙 (Obj Y)) (SplitReplay.regroup K)) at rolled
  rw [programs_regroup_square, ← Category.assoc, SplitReplay.ungroup_regroup, Category.id_comp] at rolled
  have eq : (Proj).map (ofRegion source.property) = (Proj).map (ofRegion target.property) := by
    apply lifted_entry_ext
    intro b
    have sourceArrow : ofRegion source.property = SplitReplay.bitTag i ≫ iterate (programsBitStep t.program) :=
      SplitReplay.literal_bits_entry i rows hb (fun _ => rfl)
    rw [sourceArrow, rolled,
      ← Category.assoc (SplitReplay.bitTag i), ← Category.assoc (injectBit b), SplitReplay.constructor_regroup (i,b),
      show injectBit b ≫ ofRegion target.property = _ from unit_entered c.row entry b]
    simpa only [Function.comp_apply, residualState_index] using
      projected_enter _ (closed_square c) (residualIndex (i,b))
  have specialize : WithGuardedTablePacking.Eqv false [Bit] (t.enter i)
      (.cfg (.br i.val (.var 0)) (K+1) (fun j => (rows j).written)) (Bits m) :=
    .cfg (fun _ => Bit) (.refl (SplitReplay.old_entry_typed (m := m) i).hasType)
      (fun j => program_tree_row (t.program j))
  have retract := WithGuardedTablePacking.retraction false (fun _ => Bit) (SplitReplay.old_entry_typed (m := m) i) hb
  exact ((WithPhaseUniformity.ofTablePacking false (specialize.trans retract)).trans
    (readbacks_eqv source.property target.property eq)).trans (retract_unit c.row entry).symm

private theorem spin_square (rows : Fin (N+1) → Plan N m) (spin : rows 0 = spinPlan N m) :
    unitStep (fun _ => spinPlan 0 m) ≫ coprod.map (𝟙 (Obj Y)) (ClassMaps.packedMap (X := U) (fun _ : Fin 1 => 0)) =
      ClassMaps.packedMap (X := U) (fun _ : Fin 1 => 0) ≫ unitStep rows := by
  apply ClassMaps.packed_ext
  intro i
  rw [← Category.assoc, unit_at, ← Category.assoc, ClassMaps.packedMap_at, unit_at, spin]
  simp only [spinPlan, jump_row, Category.assoc, coprod.inr_map]
  rw [← Category.assoc (posTag (N := 0) 0), ClassMaps.packedMap_at]

theorem literal_spin_replay_proof (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1))
    (spin : rows 0 = spinPlan N m) (selected : ∀ b, entry b = 0) :
    WithPhaseUniformity.Eqv false [Bit] (unitCFG rows entry) (spinCFG m) (Bits m) := by
  let canonical : Fin 1 → Plan 0 m := fun _ => spinPlan 0 m
  have eq : (Proj).map (ofRegion (unitReadback canonical (fun _ => 0)).property) =
      (Proj).map (ofRegion (unitReadback rows entry).property) := by
    apply lifted_entry_ext
    intro b
    rw [unit_entered, unit_entered, selected b]
    exact projected_enter _ (spin_square rows spin) 0
  have keep := readbacks_eqv (unitReadback canonical (fun _ => 0)).property (unitReadback rows entry).property eq
  exact (retract_unit rows entry).trans (keep.symm.trans (retract_unit canonical (fun _ => 0)).symm)

theorem cycle_to_spin_proof {t : Table K m} (c : Closed t) (i : Fin (K+1))
    (closed : ∀ b, c.marked (i,b) = true) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i) (spinCFG m) (Bits m) :=
  (collapse_replay_proof c i).trans (literal_spin_replay_proof c.row (fun b => c.index (i,b)) rfl
    (fun b => by simp only [Closed.index, closed b, ite_true]))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
