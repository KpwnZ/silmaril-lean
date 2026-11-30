module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.UnitReadback
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open CategoryTheory CategoryTheory.Limits
open Silmaril.DeBruijn (lift)
open Paper.TypeCategory
open Paper.TypeCategory.Projection (productSnd)
open Paper.WithCaseBind.BitQuery (constructorBit constructorBit_value)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback (carryExit entry_route)
open CfgEta.TypeCategory (seqValueBranches)
open OrderedExits (Bits ResultTy)
open SplitReplay (U Capt tag choose emit dropUnit injectBit unitParams tag_value unitsReadbackFor)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {N m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "C" => Capt (N+1)
local notation "P" => packedExitType (Units (N+1))

@[expose] noncomputable def selectedReadback (g : ResidualGraph N m) (a : Bool → ResidualAction N m) :=
  unitsReadbackFor (selectedEntry_typed a) g.block_typed

private def packedArm (a : ResidualAction N m) (c : Tm Instr) : Tm Instr :=
  match a with
  | .exit e b => .inl (packedExitArg e.val (literal b))
  | .jump i => .inr (.pair c (packedExitArg i.val .unit))

private theorem packed_value (a : ResidualAction N m) {Γ : VCtx (Ty Empty)} {c : Tm Instr}
    (v : Tm.BranchValue Γ c Bit) : Tm.BranchValue Γ (packedArm a c) (Silmaril.coprod Y C) := by
  cases a with
  | exit e b => exact .inl (tag_value (SSA.FiniteSum.at_ofFn (fun _ => Bit) e) (literal_value b))
  | jump i => exact .inr (.pair v (tag_value (SSA.FiniteSum.at_ofFn (unitParams _) i) .unit))

private theorem packed_rename (a : ResidualAction N m) (c : Tm Instr) (ρ : Nat → Nat) :
    (packedArm a c).rename ρ = packedArm a (c.rename ρ) := by
  cases a <;> simp [packedArm, Tm.rename, SplitReplay.tag_arg_rename, SplitReplay.literal_rename]

private theorem packed_subst (a : ResidualAction N m) (c : Tm Instr) (θ : Nat → Tm Instr) :
    (packedArm a c).subst θ = packedArm a (c.subst θ) := by
  cases a <;> simp [packedArm, Tm.subst, SplitReplay.tag_arg_subst, SplitReplay.literal_subst]

private theorem route_arm (a : ResidualAction N m) :
    (a.render.lsubst (tagExits (N+1))).lsubst (liftLSubstVars (carryExit 0 (N+1))) =
      .br 0 (packedArm a (.var 1)) := by
  cases a with
  | exit e b =>
    simp [ResidualAction.render, Region.lsubst, tagExits_outward, packedArm, liftLSubstVars, carryExit,
      Region.renameVars, Region.substVars, Tm.rename, Tm.subst, Tm.singleSubst, Tm.consSubst,
      SplitReplay.tag_arg_subst, lift]
  | jump j =>
    simp [ResidualAction.render, Region.lsubst, tagExits_local j.isLt, packedArm, liftLSubstVars, carryExit,
      Region.renameVars, Region.substVars, Tm.rename, Tm.subst, Tm.singleSubst, Tm.consSubst,
      SplitReplay.tag_arg_rename, SplitReplay.tag_arg_subst, lift, j.isLt]

private theorem selected_route (a : Bool → ResidualAction N m) (b : Bool) :
    injectBit b ≫ ofRegion (entry_route (unitParams (N+1))
      (tagExits_entry (unitParams (N+1)) (selectedEntry_typed a))) =
      emit (packed_value (a b) (constructorBit_value b (.var (i := 0) rfl))) := by
  let arm (q : Bool) : Region Instr := .br 0 (packedArm (a q) (.var 1))
  let ht (q : Bool) : ValueBranches [U,Bit] (arm q) [Silmaril.coprod Y C] :=
    .br rfl (packed_value (a q) (.var (i := 1) rfl))
  let hc := ValueBranches.case (.var (i := 0) rfl) (ht false) (ht true)
  have route : ofRegion (entry_route (unitParams (N+1))
      (tagExits_entry (unitParams (N+1)) (selectedEntry_typed a))) = ofRegion hc := by
    apply (ofRegion_eq_iff _ _).2
    change Paper.Eqv [Bit] (((selectedEntry a).lsubst (tagExits (N+1))).lsubst (carryExit 0 (N+1))) _ _
    unfold selectedEntry
    simp only [Region.lsubst, SplitReplay.lift_tag, route_arm]
    exact .refl hc.hasType
  have cb : Tm.BranchValue [U] (constructorBit b (.var 0) : Tm Instr) Bit :=
    constructorBit_value b (.var (i := 0) rfl)
  have constructor : injectBit b = emit cb := by
    let x : Tm.BranchValue [U] (.var 0 : Tm Instr) U := .var (i := 0) rfl
    cases b
    · have h := branch_inl_arrow (B := U) x
      rw [ofRegion_id, Category.id_comp] at h
      exact h.symm
    · have h := branch_inr_arrow (A := U) x
      rw [ofRegion_id, Category.id_comp] at h
      exact h.symm
  rw [route, constructor]
  unfold emit
  let hcBit : ValueBranches [U] (.br 0 (constructorBit b (.var 0)) : Region Instr) [Bit] := .br rfl cb
  rw [ofRegion_comp hcBit hc (seqValueBranches hcBit hc)]
  apply (ofRegion_eq_iff _ _).2
  -- Composition substitutes the constructed input into the entry case.
  change Paper.Eqv [U] (((Region.case (.var 0) (arm false) (arm true)).renameVars (lift Nat.succ)).substVars
    (Tm.singleSubst (constructorBit b (.var 0)))) _ _
  have substitute (q : Bool) :
      (arm q).substVars (Tm.liftSubst (Tm.singleSubst (constructorBit b (.var 0)))) =
        .br 0 (packedArm (a q) (constructorBit b (.var 1))) := by
    cases b <;> simp [arm, Region.substVars, packed_subst, Tm.subst, Tm.liftSubst,
      Tm.singleSubst, Tm.consSubst, constructorBit, Tm.rename]
  have ren : (Region.case (.var 0) (arm false) (arm true)).renameVars (lift Nat.succ) =
      .case (.var 0) (arm false) (arm true) := by
    simp [arm, Region.renameVars, packed_rename, Tm.rename, lift]
  rw [ren]
  change Paper.Eqv [U] (.case (constructorBit b (.var 0))
    ((arm false).substVars (Tm.liftSubst (Tm.singleSubst (constructorBit b (.var 0)))))
    ((arm true).substVars (Tm.liftSubst (Tm.singleSubst (constructorBit b (.var 0)))))) _ _
  rw [substitute, substitute]
  have ht' (q : Bool) :
      HasType [U,U] (.br 0 (packedArm (a q) (constructorBit b (.var 1)))) [Silmaril.coprod Y C] :=
    .br rfl (packed_value (a q) (constructorBit_value b (.var (i := 1) rfl))).hasType
  cases b
  · refine .cfgEta (.native (.trans (.base (.caseInl (.var (i := 0) rfl) (ht' false) (ht' true))) ?_))
    simpa [Region.substVars, packed_subst, Tm.subst, Tm.singleSubst, Tm.consSubst, constructorBit] using
      SubstitutionEquiv.letValue (.var (i := 0) rfl) (ht' false)
  · refine .cfgEta (.native (.trans (.base (.caseInr (.var (i := 0) rfl) (ht' false) (ht' true))) ?_))
    simpa [Region.substVars, packed_subst, Tm.subst, Tm.singleSubst, Tm.consSubst, constructorBit] using
      SubstitutionEquiv.letValue (.var (i := 0) rfl) (ht' true)

@[expose] noncomputable def rightLeg (g : ResidualGraph N m) : ResidualAction N m → (Obj U ⟶ Obj Y)
  | .exit e b => choose b ≫ tag (fun _ : Fin m => Bit) e
  | .jump j => dropUnit ≫ posTag j ≫ iterate (graphStep g)

theorem literal_units_selected (a : Bool → ResidualAction N m)
    (rows : Fin (N+1) → SplitReplay.Tree (Units (N+1)) m U)
    {blocks : Fin (N+1) → Region Instr} (hb : ∀ j, ValueBranches [U,Bit] (blocks j) (Units (N+1) ++ Bits m))
    (written : ∀ j, (rows j).written = blocks j) (b : Bool) :
    injectBit b ≫ ofRegion (unitsReadbackFor (selectedEntry_typed a) hb).property =
      (match a b with
      | .exit e v => choose v ≫ tag (fun _ : Fin m => Bit) e
      | .jump j => dropUnit ≫ posTag j ≫ iterate (SplitReplay.unitsStep rows)) := by
  rw [SplitReplay.units_readback_factor (selectedEntry_typed a) rows hb written,
    ← Category.assoc, selected_route]
  cases h : a b with
  | exit e v =>
    have hv := tag_value (SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) e)
      (literal_value (Γ := [U]) v)
    change emit (.inl hv) ≫ _ = choose v ≫ tag (fun _ : Fin m => Bit) e
    rw [show emit (.inl hv) = emit hv ≫ sumInl Y C from branch_inl_arrow (B := C) hv,
      Category.assoc, sumInl_sumDesc, Category.comp_id,
      SplitReplay.emit_tag (SSA.FiniteSum.at_ofFn (fun _ => Bit) e) (literal_value v)]
    rfl
  | jump j =>
    let hv := tag_value (SSA.FiniteSum.at_ofFn (unitParams (N+1)) j)
      (.unit : Tm.BranchValue [U] (.unit : Tm Instr) U)
    let p : Tm.BranchValue [U] _ C := .pair (constructorBit_value b (.var (i := 0) rfl)) hv
    change emit (.inr p) ≫ _ = dropUnit ≫ posTag j ≫ iterate (SplitReplay.unitsStep rows)
    rw [show emit (.inr p) = emit p ≫ sumInr Y C from branch_inr_arrow (A := Y) p,
      Category.assoc, sumInr_sumDesc, ← Category.assoc, SplitReplay.drop_entry (fun _ => j) b, Category.assoc]

theorem literal_selected_entry (g : ResidualGraph N m) (a : Bool → ResidualAction N m) (b : Bool) :
    injectBit b ≫ ofRegion (selectedReadback g a).property = rightLeg g (a b) :=
  literal_units_selected a (unitRow g) g.block_typed (unit_row_written g) b

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
