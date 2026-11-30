module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Replay
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Bekic.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClassMaps.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U rowArrow dropUnit injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {N m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => Obj (ResultTy m)
local notation "P" => ClassMaps.Tags U N
local notation "W" rows => ClassMaps.Tags U (workerCount rows)

theorem at_base (rows : Fin (N+1) → Plan N m) (i : Fin (N+1)) :
    atRow rows (baseTag rows i) = rows i := by
  simp only [atRow, baseTag, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

theorem at_worker (rows : Fin (N+1) → Plan N m) (i : Fin (workerCount rows+1)) :
    atRow rows (workerTag rows i) = worker rows i := by
  simp only [atRow, workerTag, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

theorem proper_in_requests (rows : Fin (N+1) → Plan N m) (j : Fin (N+1)) :
    properRequests (rows j) ⊆ requests rows :=
  fun _ h => List.mem_flatMap.2 ⟨rows j, List.mem_ofFn.2 ⟨j,rfl⟩, h⟩

theorem worker_at (rows : Fin (N+1) → Plan N m) (p : Plan N m) (h : p ∈ requests rows) :
    worker rows (index rows p) = p := by
  simp only [worker, index, dite_eq_left h, List.get_eq_getElem, List.getElem_cons_succ]
  exact List.getElem_idxOf (x := p) (xs := requests rows) _

private noncomputable def routeArrow (rows : Fin (N+1) → Plan N m) :
    Plan N m → (Obj U ⟶ (Y ⨿ Obj P) ⨿ Obj (W rows))
  | .stop a => rowArrow (rowsTree (.stop a)) ≫ coprod.inl
  | p@(.ask ..) => dropUnit ≫ posTag (index rows p) ≫ coprod.inr

private noncomputable def oneArrow (rows : Fin (N+1) → Plan N m) :
    Plan N m → (Obj U ⟶ (Y ⨿ Obj P) ⨿ Obj (W rows))
  | .stop a => routeArrow rows (.stop a)
  | .ask op q a b c d => call op q
    (routeArrow rows a) (routeArrow rows b) (routeArrow rows c) (routeArrow rows d)

private noncomputable def baseBlock (rows : Fin (N+1) → Plan N m) :
    Obj P ⟶ (Y ⨿ Obj P) ⨿ Obj (W rows) :=
  ClassMaps.packedDesc (oneArrow rows ∘ rows)

private noncomputable def workers (rows : Fin (N+1) → Plan N m) :
    Obj (W rows) ⟶ (Y ⨿ Obj P) ⨿ Obj (W rows) :=
  ClassMaps.packedDesc (oneArrow rows ∘ worker rows)

private noncomputable def finish (rows : Fin (N+1) → Plan N m) :
    (Y ⨿ Obj P) ⨿ Obj (W rows) ⟶ Y ⨿ Obj P :=
  coprod.desc (𝟙 _) (iterate (workers rows))

private theorem inline_subtree (rows : Fin (N+1) → Plan N m) (p : Plan N m)
    (available : p.requests ⊆ requests rows) :
    routeArrow rows p ≫ finish rows = rowArrow (rowsTree p) := by
  induction p with
  | stop a => simp only [routeArrow, finish, Category.assoc, coprod.inl_desc, Category.comp_id]
  | ask op q a b c d ha hb hc hd =>
    let p : Plan N m := .ask op q a b c d
    have mem : p ∈ requests rows := available (by simp [p, Plan.requests])
    have loop : posTag (index rows p) ≫ iterate (workers rows) = oneArrow rows p ≫ finish rows := by
      conv_lhs => rw [iterate_fixpoint, ← Category.assoc]
      rw [workers, ClassMaps.packedDesc_at, Function.comp_apply, worker_at rows p mem]
      rfl
    have h₁ := ha (fun _ h => available (by simp [Plan.requests,h]))
    have h₂ := hb (fun _ h => available (by simp [Plan.requests,h]))
    have h₃ := hc (fun _ h => available (by simp [Plan.requests,h]))
    have h₄ := hd (fun _ h => available (by simp [Plan.requests,h]))
    change (dropUnit ≫ posTag (index rows p) ≫ coprod.inr) ≫ finish rows = _
    have enter : coprod.inr ≫ finish rows = iterate (workers rows) := coprod.inr_desc _ _
    simp only [Category.assoc, enter, loop, p, oneArrow, call_comp, h₁, h₂, h₃, h₄, ← tree_ask]
    exact ignores_unit _

private theorem inline_base (rows : Fin (N+1) → Plan N m) :
    baseBlock rows ≫ finish rows = unitStep rows := by
  apply ClassMaps.packed_ext
  intro j
  rw [← Category.assoc, baseBlock, ClassMaps.packedDesc_at, Function.comp_apply, unit_at]
  have available := proper_in_requests rows j
  cases he : rows j with
  | stop a => simp only [oneArrow, routeArrow, finish, Category.assoc, coprod.inl_desc, Category.comp_id]
  | ask op q a b c d =>
    rw [he] at available
    simp only [oneArrow, tree_ask, call_comp]
    congr 1 <;> apply inline_subtree <;> intro s hs <;> apply available <;> simp [properRequests, hs]

private noncomputable abbrev partition (rows : Fin (N+1) → Plan N m) :=
  ClassMaps.packedSumIso N (workerCount rows) U

private noncomputable abbrev liftGraph (rows : Fin (N+1) → Plan N m) :=
  coprod.map (𝟙 Y) (partition rows).hom

private theorem route_square (rows : Fin (N+1) → Plan N m) (p : Plan N m) :
    rowArrow (rowsTree ((FlatRow.terminal (route rows p)).plan)) ≫ liftGraph rows =
      routeArrow rows p ≫ blockRoute P (W rows) (ResultTy m) := by
  cases p with
  | stop x =>
    cases x with
    | exit e b =>
      simp only [FlatRow.plan, route, unitAction, ResidualAction.map, ResidualAction.toTransfer,
        exit_row, routeArrow, blockRoute, Category.assoc, coprod.inl_desc, coprod.inl_map, Category.id_comp]
    | jump i b =>
      simp only [FlatRow.plan, route, unitAction, ResidualAction.map, ResidualAction.toTransfer,
        jump_row, routeArrow, blockRoute, Category.assoc, coprod.inr_map, coprod.inl_desc]
      rw [← Category.assoc (posTag (baseTag rows i)), baseTag,
        ClassMaps.packedSumIso_left (K := N) (L := workerCount rows), Category.assoc]
  | ask op q a b c d =>
    simp only [FlatRow.plan, route, ResidualAction.toTransfer, jump_row, routeArrow,
      blockRoute, Category.assoc, coprod.inr_map, coprod.inr_desc]
    rw [← Category.assoc (posTag (workerTag rows (index rows (.ask op q a b c d)))), workerTag,
      ClassMaps.packedSumIso_right (K := N) (L := workerCount rows), Category.assoc]

private theorem row_square (rows : Fin (N+1) → Plan N m) (p : Plan N m) :
    rowArrow (rowsTree ((flatRow rows p).plan)) ≫ liftGraph rows =
      oneArrow rows p ≫ blockRoute P (W rows) (ResultTy m) := by
  cases p with
  | stop a => exact route_square rows (.stop a)
  | ask op q a b c d =>
    simp only [flatRow, FlatRow.plan, arm, Bool.false_eq_true, ↓reduceIte, tree_ask, call_comp, oneArrow]
    congr 1 <;> apply route_square

private theorem flat_square (rows : Fin (N+1) → Plan N m) :
    unitStep (fun i => (flat rows i).plan) ≫ liftGraph rows =
      (partition rows).hom ≫ blockStep P (W rows) (baseBlock rows) (workers rows) := by
  apply ClassMaps.packed_ext
  intro j
  induction j using Fin.addCases (m := N+1) (n := workerCount rows+1) with
  | left i =>
    rw [← Category.assoc, unit_at, flat, row_square, ← Category.assoc,
      ClassMaps.packedSumIso_left (K := N) (L := workerCount rows), Category.assoc]
    have leg : sumInl P (W rows) ≫ blockStep P (W rows) (baseBlock rows) (workers rows) =
        baseBlock rows ≫ blockRoute P (W rows) (ResultTy m) := sumInl_sumDesc _ _
    rw [leg, ← Category.assoc, baseBlock, ClassMaps.packedDesc_at, Function.comp_apply]
    exact congrArg (fun p => oneArrow rows p ≫ _) (at_base rows i)
  | right i =>
    rw [← Category.assoc, unit_at, flat, row_square, ← Category.assoc,
      ClassMaps.packedSumIso_right (K := N) (L := workerCount rows), Category.assoc]
    have leg : sumInr P (W rows) ≫ blockStep P (W rows) (baseBlock rows) (workers rows) =
        workers rows ≫ blockRoute P (W rows) (ResultTy m) := sumInr_sumDesc _ _
    rw [leg, ← Category.assoc, workers, ClassMaps.packedDesc_at, Function.comp_apply]
    exact congrArg (fun p => oneArrow rows p ≫ _) (at_worker rows i)

private theorem entered (rows : Fin (N+1) → Plan N m) (i : Fin (N+1)) :
    posTag (baseTag rows i) ≫ iterate (unitStep (fun j => (flat rows j).plan)) =
      posTag i ≫ iterate (unitStep rows) := by
  let step := unitStep (fun j => (flat rows j).plan)
  have conj := iterate_uniformity_iso (partition rows) step
  change iterate step = (partition rows).hom ≫
    iterate ((partition rows).inv ≫ step ≫ liftGraph rows) at conj
  dsimp only [step] at conj
  rw [flat_square, Iso.inv_hom_id_assoc] at conj
  have solve : sumInl P (W rows) ≫ iterate (blockStep P (W rows) (baseBlock rows) (workers rows)) =
      iterate (baseBlock rows ≫ finish rows) :=
    (iterate_blockStep P (W rows) (baseBlock rows) (workers rows)).1
  rw [conj, ← Category.assoc, baseTag, ClassMaps.packedSumIso_left (K := N) (L := workerCount rows),
    Category.assoc, solve, inline_base]

theorem selector_arrow (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (q : Bool) :
    injectBit q ≫ ofRegion (readSelected rows a).property =
      injectBit q ≫ ofRegion (readSelected (fun i => (flat rows i).plan)
        (fun b => (a b).map (baseTag rows))).property := by
  rw [select_entered, select_entered]
  cases a q with
  | exit e v =>
    simp only [ResidualAction.map, Cycles.action_exit, Category.assoc, coprod.inl_desc, Category.comp_id]
  | jump j =>
    simp only [ResidualAction.map, Cycles.action_jump, Category.assoc, coprod.inr_desc]
    rw [entered rows j]

theorem outline_proof (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) :
    WithGuardedTablePacking.Eqv false [Bit] (selectedUnitCFG rows a) (selected rows a) (Bits m) := by
  let out := fun i => (flat rows i).plan
  let b := fun q => (a q).map (baseTag rows)
  have read : ofRegion (readSelected rows a).property = ofRegion (readSelected out b).property :=
    SplitReplay.bit_ext (selector_arrow rows a)
  have decoded : WithGuardedTablePacking.Eqv false [Bit]
      ((readSelected rows a).val.lsubst (fun _ => unpackExits (Bits m)))
      ((readSelected out b).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    .paper (.lsubstPost ((ofRegion_eq_iff _ _).1 read) (readSelected rows a).property (readSelected out b).property
      (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType))
  exact (retract_selected_packing rows a).trans (decoded.trans (retract_selected_packing out b).symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline
