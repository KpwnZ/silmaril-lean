module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Blocks
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Bekic.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U Edge rowArrow fourReplyTree newEdge dropUnit injectBit bitTag unitTag regroup ungroup
  ask_arrow test_arrow bitsReadback bit_ext literal_bits_entry old_entry_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "P" => ClassMaps.Tags U (rootSize K)
local notation "W" t => ClassMaps.Tags U (workerSize t)

private noncomputable abbrev packed (t : Table K m) := ClassMaps.packedSumIso (rootSize K) (workerSize t) U

private noncomputable abbrev liftGraph (t : Table K m) := coprod.map (𝟙 (Obj Y)) (packed t).hom

private theorem route_square (t : Table K m) (p : Plan K m) :
    rowArrow (.leaf (A := U) (unitEdge (t.route p))) ≫ liftGraph t =
      routeArrow t p ≫ blockRoute P (W t) Y := by
  cases p with
  | stop a =>
    cases a with
    | exit i b =>
      simp only [Table.route, unitEdge, routeArrow, residualEdge, newEdge, Transfer.action, SplitReplay.out_arrow, blockRoute,
        Category.assoc, coprod.inl_map, Category.id_comp, coprod.inl_desc]
    | jump i b =>
      have left := SplitReplay.next_arrow (m := m) (A := U)
        (ClassMaps.atPos (X := U) (rootTag t (residualIndex (K := K) (i,b)))) .unit
      have right := SplitReplay.next_arrow (m := m) (A := U)
        (ClassMaps.atPos (X := U) (residualIndex (K := K) (i,b))) .unit
      change rowArrow (.leaf (A := U) (Edge.next _ .unit)) ≫ _ =
        (rowArrow (.leaf (A := U) (Edge.next _ .unit)) ≫ coprod.inl) ≫ _
      rw [left, right]
      simp only [blockRoute, Category.assoc, coprod.inr_map, coprod.inl_desc]
      rw [← Category.assoc (posTag (rootTag t (residualIndex (K := K) (i,b)))), rootTag,
        ClassMaps.packedSumIso_left (K := rootSize K) (L := workerSize t), Category.assoc]
  | ask op q a b c d =>
    let i := t.index (.ask op q a b c d)
    rw [Table.route, unitEdge, SplitReplay.next_arrow, routeArrow]
    change (dropUnit ≫ posTag (workerTag t i) ≫ coprod.inr) ≫ _ = _
    simp only [blockRoute, Category.assoc, coprod.inr_map, coprod.inr_desc]
    rw [← Category.assoc (posTag (workerTag t i)), workerTag,
      ClassMaps.packedSumIso_right (K := rootSize K) (L := workerSize t), Category.assoc]

private theorem arrow_at (t : Table K m) (j : Fin (size t+1)) :
    rowArrow (unitRow t.residual j) ≫ liftGraph t =
      oneRow t (t.atRow j) ≫ blockRoute P (W t) Y := by
  let row := (t.atRow j).header
  change rowArrow (fourReplyTree (A := U) row.1 row.2.1
    (fun tag pl => unitEdge (t.route (row.2.2 tag pl)))) ≫ _ =
      call row.1 row.2.1 (routeArrow t (row.2.2 false false)) (routeArrow t (row.2.2 false true))
        (routeArrow t (row.2.2 true false)) (routeArrow t (row.2.2 true true)) ≫ _
  have h : rowArrow (fourReplyTree (A := U) row.1 row.2.1
      (fun tag pl => unitEdge (t.route (row.2.2 tag pl)))) =
      call row.1 row.2.1
        (rowArrow (.leaf (unitEdge (t.route (row.2.2 false false)))))
        (rowArrow (.leaf (unitEdge (t.route (row.2.2 false true)))))
        (rowArrow (.leaf (unitEdge (t.route (row.2.2 true false)))))
        (rowArrow (.leaf (unitEdge (t.route (row.2.2 true true))))) := by
    simp only [fourReplyTree, call, ask_arrow, test_arrow]
  rw [h, call_comp, call_comp]
  simp only [route_square]

private theorem flat_square (t : Table K m) :
    graphStep t.residual ≫ liftGraph t = (packed t).hom ≫ blockStep P (W t) (rootBlock t) (workerBlock t) := by
  apply ClassMaps.packed_ext
  intro j
  induction j using Fin.addCases (m := count K) (n := workerSize t+1) with
  | left i =>
    rw [← Category.assoc, graphStep_at, arrow_at, ← Category.assoc,
      ClassMaps.packedSumIso_left (K := rootSize K) (L := workerSize t), Category.assoc]
    have leg : sumInl P (W t) ≫ blockStep P (W t) (rootBlock t) (workerBlock t) = rootBlock t ≫ blockRoute P (W t) Y :=
      sumInl_sumDesc _ _
    rw [leg, ← Category.assoc, rootBlock, ClassMaps.packedDesc_at]
    simp only [Table.atRow, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
  | right i =>
    rw [← Category.assoc, graphStep_at, arrow_at, ← Category.assoc,
      ClassMaps.packedSumIso_right (K := rootSize K) (L := workerSize t), Category.assoc]
    have leg : sumInr P (W t) ≫ blockStep P (W t) (rootBlock t) (workerBlock t) = workerBlock t ≫ blockRoute P (W t) Y :=
      sumInr_sumDesc _ _
    rw [leg, ← Category.assoc, workerBlock, ClassMaps.packedDesc_at]
    simp only [Table.atRow, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

private theorem outlined_root (t : Table K m) (i : Fin (count K)) :
    posTag (rootTag t i) ≫ iterate (graphStep t.residual) = posTag i ≫ iterate (groupedStep t) := by
  have unfoldLoop := iterate_uniformity_iso (packed t) (graphStep t.residual)
  change iterate (graphStep t.residual) = (packed t).hom ≫
    iterate ((packed t).inv ≫ graphStep t.residual ≫ liftGraph t) at unfoldLoop
  rw [flat_square, Iso.inv_hom_id_assoc] at unfoldLoop
  have solve : sumInl P (W t) ≫ iterate (blockStep P (W t) (rootBlock t) (workerBlock t)) =
      iterate (rootBlock t ≫ finish t) :=
    (iterate_blockStep P (W t) (rootBlock t) (workerBlock t)).1
  rw [unfoldLoop, ← Category.assoc, rootTag, ClassMaps.packedSumIso_left (K := rootSize K) (L := workerSize t),
    Category.assoc, solve, inline_root t]

theorem entered_step (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    injectBit q ≫ bitTag i ≫ iterate (bitStep t) =
      posTag (rootEntry t i q) ≫ iterate (graphStep t.residual) := by
  have regrouped : iterate (bitStep t) = regroup K ≫ iterate (groupedStep t) := by
    have h := iterate_uniformity_iso (SplitReplay.iso K) (bitStep t)
    change iterate (bitStep t) = regroup K ≫
      iterate (ungroup K ≫ bitStep t ≫ coprod.map (𝟙 (Obj Y)) (regroup K)) at h
    rw [regroup_square, ← Category.assoc, SplitReplay.ungroup_regroup, Category.id_comp] at h
    exact h
  rw [regrouped, ← Category.assoc (bitTag i), ← Category.assoc (injectBit q),
    SplitReplay.constructor_regroup (i,q), rootEntry, outlined_root]

theorem outline_replay_proof (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.outlined i) (Bits m) := by
  let hb := fun j => (bitTree t j).written_typed (Γ := [Bit])
  let left := bitsReadback i hb
  let right := graphReadback t.residual (rootEntry t i)
  have arrow : ofRegion left.property = ofRegion right.property := by
    apply bit_ext
    intro q
    rw [show ofRegion left.property = _ from literal_bits_entry i (bitTree t) hb (fun _ => rfl)]
    rw [show injectBit q ≫ ofRegion right.property = _ from graph_entry t.residual (rootEntry t i) q]
    exact entered_step t i q
  have eq := (ofRegion_eq_iff _ _).1 arrow
  have packLeft := WithGuardedTablePacking.retraction false (fun _ => Bit) (old_entry_typed (m := m) i) hb
  have packRight := WithGuardedTablePacking.retraction false (fun _ => U)
    (residualEntry_typed (m := m) (rootEntry t i)) t.residual.block_typed
  have lower : WithGuardedTablePacking.Eqv false [Bit]
      (left.val.lsubst (fun _ => unpackExits (Bits m)))
      (right.val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    .paper (.lsubstPost eq left.property right.property
      (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType))
  have specialize : WithGuardedTablePacking.Eqv false [Bit] (t.enter i)
      (.cfg (.br i.val (.var 0)) (K+1) (fun j => (bitTree t j).written)) (Bits m) :=
    .cfg (fun _ => Bit) (.refl (old_entry_typed (m := m) i).hasType) (bit_tree_row t)
  exact specialize.trans (packLeft.trans (lower.trans packRight.symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
