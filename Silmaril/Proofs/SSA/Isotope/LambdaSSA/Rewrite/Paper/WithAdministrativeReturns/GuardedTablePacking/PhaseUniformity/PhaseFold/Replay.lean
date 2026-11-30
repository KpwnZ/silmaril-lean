module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.PhaseFold.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RouterTables

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofRegion ofRegion_comp iterate phaseFold classFold)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.BitLoop (State)
open Paper.WithCaseReturns.BinaryFold (JoinedStep)
open CfgEta.TypeCategory (seqValueBranches)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables

private theorem rename_act (ρ : Fin 2 → Fin 1) (leaf : NLeaf 1) (b : Bool) :
    (leaf.rename ρ).toAct b = (leaf.toAct b).map ρ := by
  cases leaf <;> rfl

set_option backward.isDefEq.respectTransparency false

theorem replay_proof {two : NTable 1} {one : NTable 0} (cert : two.PhaseFold one) :
    WithGuardedTablePacking.Eqv false [Bit] two.source one.source [Bit] := by
  let s := two.router
  let t := one.router
  let ρ : Fin 2 → Fin 1 := fun _ => one.start
  let f := classFold (Φ := signature.Instr) State ρ
  let S := JoinedStep (τ := Ty Empty) (Φ := signature.Instr) false
  let F := Paper.Extension.Singleton.projection S
  have prog (i : Fin 2) : s.prog i = t.prog (ρ i) := by
    simp only [s, t, ρ, NTable.router, Router.ofLabels, cert.label]
  have act (i : Fin 2) (tag pl : Bool) : t.act (ρ i) tag pl = (s.act i tag pl).map ρ := by
    have e := congrArg (NLeaf.toAct · pl) (cert.branch i tag).symm
    cases tag <;> simpa only [s, t, ρ, NTable.router, Router.ofLabels, NTable.act, rename_act] using e
  have square := rows_square s.rows_typed t.rows_typed f ρ (class_inj ρ)
    (router_row_map s t f ρ (class_inj ρ) prog act)
  have fold : f = phaseFold State 1 := classFold_zero ρ
  rw [fold] at square
  have loops := Paper.WithCaseReturns.BinaryFold.phase_fold_uniform false _ _ square
  rw [← fold] at loops
  have entered : F.map (ofRegion (s.entered_typed two.start)) =
      F.map (ofRegion (t.entered_typed one.start)) := by
    change F.map (ofRegion (dispatchEntered_typed s.rows_typed two.start)) =
      F.map (ofRegion (dispatchEntered_typed t.rows_typed (ρ two.start)))
    rw [dispatchEntered_arrow s.rows_typed two.start, dispatchEntered_arrow t.rows_typed (ρ two.start),
      dispatchLoop_arrow s.rows_typed, dispatchLoop_arrow t.rows_typed,
      F.map_comp, loops, ← F.map_comp, ← Category.assoc, class_inj]
  let hs := seqValueBranches bitState_typed (s.entered_typed two.start)
  let ht := seqValueBranches bitState_typed (t.entered_typed one.start)
  have underEntry : F.map (ofRegion hs) = F.map (ofRegion ht) := by
    rw [← ofRegion_comp bitState_typed (s.entered_typed two.start) hs,
      ← ofRegion_comp bitState_typed (t.entered_typed one.start) ht,
      F.map_comp, F.map_comp, entered]
  have replay := (Paper.Extension.Singleton.ofRegion_eq_iff S hs ht).1 underEntry
  exact two.source_eqv_entered.trans ((replay.mapSeed
    (fun h => .inl (.inl (.inl (.inl (.inl h)))))).trans one.source_eqv_entered.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold
