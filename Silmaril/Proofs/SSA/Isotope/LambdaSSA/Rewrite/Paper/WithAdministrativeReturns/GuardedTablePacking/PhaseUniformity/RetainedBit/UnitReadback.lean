module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClassMaps.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Readback

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Coproducts.Projection.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (Edge fourReplyTree rowArrow unitsStep dropUnit unitsReadback injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {N m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "U" => (Ty.unit : Ty Empty)
local notation "Y" => ResultTy m

noncomputable abbrev posTag {N : Nat} (i : Fin (N+1)) := ClassMaps.tag (X := U) i

@[expose] def unitEdge {N : Nat} : ResidualAction N m → Edge (Units (N+1)) m
  | .jump i => .next (SSA.FiniteSum.at_ofFn (fun _ => U) i) .unit
  | .exit e b => .out e b

@[expose] def unitRow {N : Nat} (g : ResidualGraph N m) (i : Fin (N+1)) : SplitReplay.Tree (Units (N+1)) m U :=
  fourReplyTree (g.opcode i) (g.query i) (fun tag pl => unitEdge (g.action i tag pl))

private theorem unit_edge_written {N : Nat} (a : ResidualAction N m) : (unitEdge a).written = a.render := by
  cases a <;> simp [unitEdge, Edge.written, ResidualAction.render, SplitReplay.Payload.term, Units]

theorem unit_row_written {N : Nat} (g : ResidualGraph N m) (i : Fin (N+1)) :
    (unitRow g i).written = g.block i := by
  simp [SplitReplay.Tree.written, unitRow, fourReplyTree, SplitReplay.Tree.render, unit_edge_written, ResidualGraph.block]

@[expose] noncomputable def graphStep (g : ResidualGraph N m) :
    Obj (ClassMaps.Tags U N) ⟶ Obj Y ⨿ Obj (ClassMaps.Tags U N) :=
  unitsStep (unitRow g)

theorem graphStep_at (g : ResidualGraph N m) (i : Fin (N+1)) :
    posTag i ≫ graphStep g = rowArrow (unitRow g i) :=
  SplitReplay.free_at (fun _ => U) (unitRow g) i

@[expose] noncomputable def graphReadback (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) :=
  unitsReadback entry g.block_typed

theorem graph_entry (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) (b : Bool) :
    injectBit b ≫ ofRegion (graphReadback g entry).property =
      posTag (entry b) ≫ iterate (graphStep g) := by
  apply SplitReplay.literal_units_entry entry (unitRow g) g.block_typed (unit_row_written g)
  change dropUnit ≫ posTag (entry b) ≫ graphStep g = posTag (entry b) ≫ graphStep g
  rw [graphStep_at, unitRow]
  exact SplitReplay.request_ignores_unit _ _ _


local notation "Q" => WithPhaseUniformity.Step (τ := Ty Empty) (Φ := Instr) false
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := Instr) false

theorem lifted_entry_ext {T : Ty Empty} {f g : Obj Bit ⟶ Obj T}
    (h : ∀ b, (Proj).map (injectBit b ≫ f) = (Proj).map (injectBit b ≫ g)) :
    (Proj).map f = (Proj).map g := by
  apply BinaryCofan.IsColimit.hom_ext (Paper.Extension.Singleton.sumCofanIsColimit Q U U)
  · rw [← Paper.Extension.Singleton.projection_sumCofan_inl Q U U]
    have inj : (Paper.TypeCategory.sumCofan (Φ := Instr) U U).inl = injectBit false := by
      change _ = coprod.inl ≫ (Paper.TypeCategory.sumIso U U).inv
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (· ≫ (Paper.TypeCategory.sumIso (Φ := Instr) U U).inv)
          (Paper.TypeCategory.sumCofan_inl_sumIso_hom (Φ := Instr) U U)
    rw [inj]
    simpa only [Functor.map_comp] using h false
  · rw [← Paper.Extension.Singleton.projection_sumCofan_inr Q U U]
    have inj : (Paper.TypeCategory.sumCofan (Φ := Instr) U U).inr = injectBit true := by
      change _ = coprod.inr ≫ (Paper.TypeCategory.sumIso U U).inv
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (· ≫ (Paper.TypeCategory.sumIso (Φ := Instr) U U).inv)
          (Paper.TypeCategory.sumCofan_inr_sumIso_hom (Φ := Instr) U U)
    rw [inj]
    simpa only [Functor.map_comp] using h true

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
