module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.SelectiveFold.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Selective.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Completion.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RouterTables

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.SelectiveFold

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType ofRegion ofRegion_comp iterate classFold phaseInj phaseInj_base phaseInj_zero
  phaseInj_succ iterate_uniformity_iso)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.BitLoop (State)
open Paper.WithCaseReturns.BinaryFold (JoinedStep foldLast foldLastIndex phaseInj_foldLast foldLast_uniform)
open CfgEta.TypeCategory (seqValueBranches)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables

set_option backward.isDefEq.respectTransparency false

local notation "S" => JoinedStep (τ := Ty Empty) (Φ := signature.Instr) false
local notation "F" => Paper.Extension.Singleton.projection S
local notation "X" => ofType (Φ := signature.Instr)

private theorem injArr_eq : ∀ (n : Nat) (i : Fin (n + 1)),
    injArr n i = phaseInj (Φ := signature.Instr) State n i
  | 0, i => by rw [Fin.eq_zero i, injArr_base, phaseInj_base]
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [injArr_zero, phaseInj_zero]
      rfl
    · rw [injArr_succ, phaseInj_succ, injArr_eq n]
      rfl

private noncomputable def stateIso {n : Nat} (σ : Fin (n + 1) ≃ Fin (n + 1)) :
    X (States n) ≅ X (States n) where
  hom := classFold State σ
  inv := classFold State σ.symm
  hom_inv_id := by
    apply inj_ext n
    intro i
    rw [reassoc_of% (class_inj σ i), class_inj, σ.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    apply inj_ext n
    intro i
    rw [reassoc_of% (class_inj σ.symm i), class_inj, σ.apply_symm_apply, Category.comp_id]

private theorem uniform {K : Nat} (ρ : Fin (K + 3) → Fin (K + 2))
    (σ : Fin (K + 3) ≃ Fin (K + 3)) (υ : Fin (K + 2) ≃ Fin (K + 2))
    (layout : ∀ i, foldLastIndex (K + 1) (σ i) = υ (ρ i))
    (f : X (States (K + 2)) ⟶ X Bit ⨿ X (States (K + 2)))
    (g : X (States (K + 1)) ⟶ X Bit ⨿ X (States (K + 1)))
    (square : f ≫ coprod.map (𝟙 _) (classFold State ρ) = classFold State ρ ≫ g) :
    (F).map (iterate f) = (F).map (classFold State ρ ≫ iterate g) := by
  let e := stateIso σ
  let d := stateIso υ
  let h := foldLast (Φ := signature.Instr) State (K + 1)
  let m := classFold (Φ := signature.Instr) State ρ
  change f ≫ coprod.map (𝟙 _) m = m ≫ g at square
  have commute : m ≫ d.hom = e.hom ≫ h := by
    apply inj_ext (K + 2)
    intro i
    change injArr (K + 2) i ≫ m ≫ classFold State υ =
      injArr (K + 2) i ≫ classFold State σ ≫ h
    rw [reassoc_of% (class_inj ρ i), class_inj, reassoc_of% (class_inj σ i)]
    simp only [h, injArr_eq, phaseInj_foldLast, layout]
  have commute_inv : e.inv ≫ m = h ≫ d.inv := by
    calc
      _ = e.inv ≫ (m ≫ d.hom) ≫ d.inv := by simp
      _ = _ := by rw [commute]; simp
  let f' := e.inv ≫ f ≫ coprod.map (𝟙 _) e.hom
  let g' := d.inv ≫ g ≫ coprod.map (𝟙 _) d.hom
  have square' : f' ≫ coprod.map (𝟙 _) h = h ≫ g' := by
    calc
      _ = e.inv ≫ (f ≫ coprod.map (𝟙 _) m) ≫ coprod.map (𝟙 _) d.hom := by
        simp only [f', Category.assoc, coprod.map_map, Category.id_comp, ← commute]
      _ = _ := by rw [square]; simp only [g', Category.assoc, ← reassoc_of% commute_inv]
  have loops := foldLast_uniform false State (K + 1) f' g' square'
  rw [iterate_uniformity_iso e f, iterate_uniformity_iso d g, (F).map_comp]
  change (F).map e.hom ≫ (F).map (iterate f') = (F).map (m ≫ d.hom ≫ iterate g')
  rw [loops, ← (F).map_comp, ← Category.assoc, ← commute, Category.assoc]

private theorem rename_act {K : Nat} (ρ : Fin (K + 3) → Fin (K + 2)) (leaf : NLeaf (K + 2)) (b : Bool) :
    (leaf.rename ρ).toAct b = (leaf.toAct b).map ρ := by
  cases leaf <;> rfl

theorem replay_proof {K : Nat} {large : NTable (K + 2)} {small : NTable (K + 1)}
    {ρ : Fin (K + 3) → Fin (K + 2)} (cert : large.SelectiveFold small ρ) :
    WithGuardedTablePacking.Eqv false [Bit] large.source small.source [Bit] := by
  obtain ⟨σ, υ, layout⟩ := cert.layout
  let s := large.router
  let t := small.router
  let m := classFold (Φ := signature.Instr) State ρ
  have prog (i : Fin (K + 3)) : s.prog i = t.prog (ρ i) := by
    simp only [s, t, NTable.router, Router.ofLabels, cert.label]
  have act (i : Fin (K + 3)) (tag pl : Bool) : t.act (ρ i) tag pl = (s.act i tag pl).map ρ := by
    have e := congrArg (NLeaf.toAct · pl) (cert.branch i tag).symm
    cases tag <;> simpa only [s, t, NTable.router, Router.ofLabels, NTable.act, rename_act] using e
  have square := rows_square s.rows_typed t.rows_typed m ρ (class_inj ρ)
    (router_row_map s t m ρ (class_inj ρ) prog act)
  have loops := uniform ρ σ υ layout _ _ square
  have entered : (F).map (ofRegion (s.entered_typed large.start)) =
      (F).map (ofRegion (t.entered_typed small.start)) := by
    change (F).map (ofRegion (dispatchEntered_typed s.rows_typed large.start)) =
      (F).map (ofRegion (dispatchEntered_typed t.rows_typed small.start))
    rw [dispatchEntered_arrow s.rows_typed large.start, dispatchEntered_arrow t.rows_typed small.start,
      dispatchLoop_arrow s.rows_typed, dispatchLoop_arrow t.rows_typed,
      (F).map_comp, loops, ← (F).map_comp, ← Category.assoc, class_inj, cert.start]
  let hs := seqValueBranches bitState_typed (s.entered_typed large.start)
  let ht := seqValueBranches bitState_typed (t.entered_typed small.start)
  have underEntry : (F).map (ofRegion hs) = (F).map (ofRegion ht) := by
    rw [← ofRegion_comp bitState_typed (s.entered_typed large.start) hs,
      ← ofRegion_comp bitState_typed (t.entered_typed small.start) ht,
      (F).map_comp, (F).map_comp, entered]
  have replay := (Paper.Extension.Singleton.ofRegion_eq_iff S hs ht).1 underEntry
  exact large.source_eqv_entered.trans ((replay.mapSeed
    (fun h => .inl (.inl (.inl (.inl (.inl h)))))).trans small.source_eqv_entered.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.SelectiveFold
