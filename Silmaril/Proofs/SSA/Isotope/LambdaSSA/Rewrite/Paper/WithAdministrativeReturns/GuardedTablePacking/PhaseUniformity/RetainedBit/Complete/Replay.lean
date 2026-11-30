module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClassMaps.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Readback
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.SplitReplay.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Coproducts.Projection.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (Edge fourReplyTree rowArrow unitsStep dropUnit unitsReadback injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K L N M m : Nat} {g : ResidualGraph N m} {h : ResidualGraph M m}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "U" => (Ty.unit : Ty Empty)
local notation "Y" => ResultTy m
local notation "Q" => WithPhaseUniformity.Step (τ := Ty Empty) (Φ := Instr) false
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := Instr) false

private noncomputable abbrev posTag {N : Nat} (i : Fin (N+1)) := ClassMaps.tag (X := U) i

private def unitEdge {N : Nat} : ResidualAction N m → Edge (Units (N+1)) m
  | .jump i => .next (SSA.FiniteSum.at_ofFn (fun _ => U) i) .unit
  | .exit e b => .out e b

private def unitRow {N : Nat} (g : ResidualGraph N m) (i : Fin (N+1)) : SplitReplay.Tree (Units (N+1)) m U :=
  fourReplyTree (g.opcode i) (g.query i) (fun tag pl => unitEdge (g.action i tag pl))

private theorem unit_edge_written {N : Nat} (a : ResidualAction N m) : (unitEdge a).written = a.render := by
  cases a <;> simp [unitEdge, Edge.written, ResidualAction.render, SplitReplay.Payload.term, Units]

private theorem unit_row_written {N : Nat} (g : ResidualGraph N m) (i : Fin (N+1)) :
    (unitRow g i).written = g.block i := by
  simp [SplitReplay.Tree.written, unitRow, fourReplyTree, SplitReplay.Tree.render, unit_edge_written, ResidualGraph.block]

private noncomputable def graphStep (g : ResidualGraph N m) :
    Obj (ClassMaps.Tags U N) ⟶ Obj Y ⨿ Obj (ClassMaps.Tags U N) :=
  unitsStep (unitRow g)

private theorem at_row (g : ResidualGraph N m) (i : Fin (N+1)) :
    posTag i ≫ graphStep g = rowArrow (unitRow g i) :=
  SplitReplay.free_at (fun _ => U) (unitRow g) i

private theorem route_square {A : Ty Empty} (f : Fin (N+1) → Fin (M+1)) (a : ResidualAction N m) :
    rowArrow (.leaf (A := A) (unitEdge a)) ≫ coprod.map (𝟙 (Obj Y)) (ClassMaps.packedMap (X := U) f) =
      rowArrow (.leaf (A := A) (unitEdge (a.map f))) := by
  cases a with
  | exit e b =>
    simp only [unitEdge, ResidualAction.map, SplitReplay.out_arrow, Category.assoc, coprod.inl_map, Category.id_comp]
  | jump j =>
    have old := SplitReplay.next_arrow (m := m) (A := A) (ClassMaps.atPos (X := U) j) .unit
    have new := SplitReplay.next_arrow (m := m) (A := A) (ClassMaps.atPos (X := U) (f j)) .unit
    rw [unitEdge, ResidualAction.map, unitEdge, old, new]
    change (dropUnit ≫ posTag j ≫ coprod.inr) ≫ _ = dropUnit ≫ posTag (f j) ≫ coprod.inr
    simp only [Category.assoc, coprod.inr_map]
    rw [← Category.assoc (posTag j), ClassMaps.packedMap_at]

private theorem residual_square {f : Fin (N+1) → Fin (M+1)} (sim : ResidualMap g h f) :
    graphStep g ≫ coprod.map (𝟙 (Obj Y)) (ClassMaps.packedMap (X := U) f) =
      ClassMaps.packedMap (X := U) f ≫ graphStep h := by
  apply ClassMaps.packed_ext
  intro j
  rw [← Category.assoc, ← Category.assoc, at_row, ClassMaps.packedMap_at, at_row]
  unfold unitRow fourReplyTree
  simp only [SplitReplay.ask_arrow, SplitReplay.test_arrow, sumDesc, Category.assoc, coprod.desc_comp,
    route_square, sim.opcode j, sim.query j, sim.action j]

private noncomputable def graphReadback (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) :=
  unitsReadback entry g.block_typed

private theorem graph_entry (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) (b : Bool) :
    injectBit b ≫ ofRegion (graphReadback g entry).property =
      posTag (entry b) ≫ iterate (graphStep g) := by
  apply SplitReplay.literal_units_entry entry (unitRow g) g.block_typed (unit_row_written g)
  change dropUnit ≫ posTag (entry b) ≫ graphStep g = posTag (entry b) ≫ graphStep g
  rw [at_row, unitRow]
  exact SplitReplay.request_ignores_unit _ _ _

private theorem lifted_entry_ext {T : Ty Empty} {f g : Obj Bit ⟶ Obj T}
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

private theorem residual_readbacks {f : Fin (N+1) → Fin (M+1)} (sim : ResidualMap g h f)
    (entry : Bool → Fin (N+1)) (entry' : Bool → Fin (M+1)) (same : ∀ b, f (entry b) = entry' b) :
    (Proj).map (ofRegion (graphReadback g entry).property) =
      (Proj).map (ofRegion (graphReadback h entry').property) := by
  have loop := ClassMaps.packedMap_uniform f (graphStep g) (graphStep h) (residual_square sim)
  apply lifted_entry_ext
  intro b
  rw [graph_entry, graph_entry, (Proj).map_comp, loop, ← (Proj).map_comp,
    ← Category.assoc, ClassMaps.packedMap_at, same]

theorem residual_replay_proof {f : Fin (N+1) → Fin (M+1)} (sim : ResidualMap g h f)
    (entry : Bool → Fin (N+1)) (entry' : Bool → Fin (M+1)) (same : ∀ b, f (entry b) = entry' b) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter entry) (h.enter entry') (Bits m) := by
  have left := WithGuardedTablePacking.retraction false (fun _ => U) (residualEntry_typed (m := m) entry) g.block_typed
  have right := WithGuardedTablePacking.retraction false (fun _ => U) (residualEntry_typed (m := m) entry') h.block_typed
  have middle := (Paper.Extension.Singleton.ofRegion_eq_iff Q
    (graphReadback g entry).property (graphReadback h entry').property).1
      (residual_readbacks sim entry entry' same)
  have dec := middle.lsubstPost (graphReadback g entry).property (graphReadback h entry').property
    (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType)
  exact (WithPhaseUniformity.ofTablePacking false left).trans (dec.trans (WithPhaseUniformity.ofTablePacking false right).symm)

private theorem residual_render (a : OrderedExits.Leaf K m × Bool) :
    (residualAction a).render = splitTransfer a := by
  rcases a with ⟨dst,b⟩
  cases dst <;> rfl

theorem split_graph_proof (t : Table K m) (i : Fin (K+1)) :
    t.split i = t.residualGraph.enter (fun q => residualIndex (i,q)) := by
  unfold Table.split ResidualGraph.enter
  congr 1
  funext j
  simp only [Table.splitBlock, Table.residualGraph, ResidualGraph.block, residual_render]

theorem common_replay_proof {t : Table K m} {u : Table L m} (c : CommonResidual t u) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) := by
  have left := residual_replay_proof c.leftMap c.entry (fun q => residualIndex (t.start,q)) c.leftEntry
  have right := residual_replay_proof c.rightMap c.entry (fun q => residualIndex (u.start,q)) c.rightEntry
  have src := WithPhaseUniformity.ofTablePacking false (t.split_replay t.start)
  have dst := WithPhaseUniformity.ofTablePacking false (u.split_replay u.start)
  rw [split_graph_proof] at src dst
  exact src.trans (left.symm.trans (right.trans dst.symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
