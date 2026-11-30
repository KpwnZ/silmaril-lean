module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ThreeCycle.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Tripling.Components.Structural.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RouterTables

/-! # Replay the three-phase cycle using structural tripling -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType ofRegion ofRegion_comp iterate classFold sumIso sumInl sumInr iterate_uniformity_iso)
open Paper.TypeCategory.ComponentTripling
  (cycle Phases thenOnRepeat iterate_cycle_at_first StructuralState)
open Paper.Extension.Singleton (projectStep iterateChosen_projectStep)
open Paper.Extension.Singleton.ThreeCycle (triple triple_step_structural projectStep_thenOnRepeat)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.BitLoop (State)
open CfgEta.TypeCategory (seqValueBranches)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables

set_option backward.isDefEq.respectTransparency false

local notation "S" => Paper.WithUnitEta.Step (τ := Ty Empty) (Φ := signature.Instr)
local notation "F" => Paper.Extension.Singleton.projection S
local notation "X" => ofType (Φ := signature.Instr)

private noncomputable def injection : Fin 3 → (X State ⟶ Phases (X State))
  | 0 => coprod.inl
  | 1 => coprod.inl ≫ coprod.inr
  | 2 => coprod.inr ≫ coprod.inr

private theorem cycle_at (g : X State ⟶ X Bit ⨿ X State) (i : Fin 3) :
    injection i ≫ cycle g = g ≫ coprod.map (𝟙 _) (injection (cycNext i)) := by
  fin_cases i <;> simp [injection, cycNext, cycle, Category.assoc]

private noncomputable def toChosen : X (States 2) ≅ Phases (X State) :=
  sumIso State (States 1) ≪≫ coprod.mapIso (Iso.refl _) (sumIso State State)

private theorem toChosen_at (i : Fin 3) : injArr 2 i ≫ toChosen.hom = injection i := by
  have left : sumInl (Φ := signature.Instr) State (States 1) ≫ toChosen.hom = coprod.inl := by
    simp [sumInl, toChosen, Category.assoc]
  have right : sumInr (Φ := signature.Instr) State (States 1) ≫ toChosen.hom =
      (sumIso State State).hom ≫ coprod.inr := by
    simp [sumInr, toChosen, Category.assoc]
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (congrArg (· ≫ toChosen.hom) (injArr_zero 1)).trans left
  · rw [injArr_succ]
    change (injArr 1 j ≫ sumInr State (States 1)) ≫ toChosen.hom = injection j.succ
    rw [Category.assoc, right, ← Category.assoc]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [injArr_zero]
      change (sumInl State State ≫ (sumIso State State).hom) ≫ coprod.inr = coprod.inl ≫ coprod.inr
      simp [sumInl]
    · rw [Fin.eq_zero k, injArr_succ, injArr_base, Category.id_comp]
      change (sumInr State State ≫ (sumIso State State).hom) ≫ coprod.inr = coprod.inr ≫ coprod.inr
      simp [sumInr]

private noncomputable def numbering (order : Fin 3 ≃ Fin 3) : X (States 2) ≅ X (States 2) where
  hom := classFold State order
  inv := classFold State order.symm
  hom_inv_id := by
    apply inj_ext 2
    intro i
    rw [reassoc_of% (class_inj order i), class_inj, order.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    apply inj_ext 2
    intro i
    rw [reassoc_of% (class_inj order.symm i), class_inj, order.apply_symm_apply, Category.comp_id]

private noncomputable def layout (order : Fin 3 ≃ Fin 3) : X (States 2) ≅ Phases (X State) :=
  numbering order ≪≫ toChosen

private theorem layout_at (order : Fin 3 ≃ Fin 3) (i : Fin 3) :
    injArr 2 i ≫ (layout order).hom = injection (order i) := by
  change injArr 2 i ≫ classFold State order ≫ toChosen.hom = _
  rw [reassoc_of% (class_inj order i), toChosen_at]

private theorem structural_iterate (g : X State ⟶ X Bit ⨿ X State) :
    (F).map (iterate (thenOnRepeat g (thenOnRepeat g g))) = (F).map (iterate g) := by
  let ty : StructuralState := .sum (.sum .unit .unit) .empty
  have e := triple_step_structural S (fun h => h) ty
    (projectStep S g)
  rw [← iterateChosen_projectStep, ← iterateChosen_projectStep, projectStep_thenOnRepeat,
    projectStep_thenOnRepeat]
  exact e

private noncomputable abbrev dispatcher {K : Nat} (t : NTable K) : X (States K) ⟶ X Bit ⨿ X (States K) :=
  ofRegion (dispatch_typed K t.router.rows_typed) ≫ (sumIso Bit (States K)).hom

private theorem row_at {K : Nat} (t : NTable K) (i : Fin (K + 1)) :
    injArr K i ≫ dispatcher t =
      ofRegion (t.router.rows_typed i) ≫ (sumIso Bit (States K)).hom := by
  rw [dispatcher, ← Category.assoc, inj_dispatch]

private theorem lift_action (next : Fin 3) (leaf : NLeaf 0) (p : Bool) :
    (cycleLeaf next leaf).toAct p = (leaf.toAct p).map (fun _ => next) := by
  cases leaf <;> rfl

variable {three : NTable 2} {one : NTable 0} {order : Fin 3 ≃ Fin 3}

private theorem row_step (cert : three.CycleLift one order) (i : Fin 3) :
    dispatcher one ≫ coprod.map (𝟙 _) (injArr 2 (cycleSuccessor order i)) =
      ofRegion (three.router.rows_typed i) ≫ (sumIso Bit (States 2)).hom := by
  let j := cycleSuccessor order i
  let cls : Fin 1 → Fin 3 := fun _ => j
  have idx (p : Fin 1) : injArr 0 p ≫ injArr 2 j = injArr 2 (cls p) := by
    rw [Fin.eq_zero p, injArr_base, Category.id_comp]
  have start : (0 : Fin 1) = one.start := (Fin.eq_zero _).symm
  have prog : one.router.prog 0 = three.router.prog i := by
    simp only [NTable.router, Router.ofLabels, start, cert.label]
  have act (tag pl : Bool) :
      three.router.act i tag pl = (one.router.act 0 tag pl).map cls := by
    cases tag <;> simp only [NTable.router, Router.ofLabels, NTable.act, cls, j, start, cert.branch, lift_action]
  exact routerRow_nat (K := 0) (K' := 2) (injArr 2 j) cls idx _ _ prog _ _ act

private theorem dispatcher_cycle (cert : three.CycleLift one order) :
    dispatcher three ≫ coprod.map (𝟙 _) (layout order).hom =
      (layout order).hom ≫ cycle (dispatcher one) := by
  apply inj_ext 2
  intro i
  rw [← Category.assoc (injArr 2 i), row_at, ← row_step cert i, Category.assoc, coprod.map_map,
    Category.id_comp, layout_at, cycleSuccessor, order.apply_symm_apply, ← cycle_at,
    ← layout_at, Category.assoc]

private theorem entered (cert : three.CycleLift one order) :
    (F).map (ofRegion (three.router.entered_typed three.start)) =
      (F).map (ofRegion (one.router.entered_typed one.start)) := by
  change (F).map (ofRegion (dispatchEntered_typed three.router.rows_typed three.start)) =
    (F).map (ofRegion (dispatchEntered_typed one.router.rows_typed one.start))
  rw [dispatchEntered_arrow three.router.rows_typed three.start, dispatchLoop_arrow three.router.rows_typed,
    dispatchEntered_arrow one.router.rows_typed one.start, dispatchLoop_arrow one.router.rows_typed]
  change (F).map (injArr 2 three.start ≫ iterate (dispatcher three)) =
    (F).map (injArr 0 one.start ≫ iterate (dispatcher one))
  have conjugate : (layout order).inv ≫ dispatcher three ≫ coprod.map (𝟙 _) (layout order).hom =
      cycle (dispatcher one) := by rw [dispatcher_cycle cert, Iso.inv_hom_id_assoc]
  rw [iterate_uniformity_iso (layout order) (dispatcher three), conjugate, ← Category.assoc,
    layout_at, cert.start, Fin.eq_zero one.start, injArr_base, Category.id_comp]
  change (F).map (coprod.inl ≫ iterate (cycle (dispatcher one))) = _
  rw [iterate_cycle_at_first]
  exact structural_iterate _

theorem replay_proof (cert : three.CycleLift one order) :
    WithGuardedTablePacking.Eqv false [Bit] three.source one.source [Bit] := by
  let hs := seqValueBranches bitState_typed (three.router.entered_typed three.start)
  let ht := seqValueBranches bitState_typed (one.router.entered_typed one.start)
  have underEntry : (F).map (ofRegion hs) = (F).map (ofRegion ht) := by
    rw [← ofRegion_comp bitState_typed (three.router.entered_typed three.start) hs,
      ← ofRegion_comp bitState_typed (one.router.entered_typed one.start) ht,
      (F).map_comp, (F).map_comp, entered cert]
  have replay := (Paper.Extension.Singleton.ofRegion_eq_iff S hs ht).1 underEntry
  exact three.source_eqv_entered.trans ((replay.mapSeed
    (fun h => .inl (.inl (.inl (.inl (.inl (.inl (Paper.WithCaseReturns.includeUnit false h)))))))).trans one.source_eqv_entered.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift
