module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Nested.Specialize
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.UnitReadback
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Outline.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Classes.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U Edge rowArrow fourReplyTree oldEdge newEdge choose dropUnit injectBit
  bitTag unitTag tag regroup ungroup iso freeRows free_at unitsStep ask_arrow test_arrow edge_square)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "B" => packedExitType (Bits (K+1))
local notation "P" => ClassMaps.Tags U (rootSize K)
local notation "R" => ClassMaps.Tags U (secondSize K)
local notation "S" => Silmaril.coprod R P

private def middle (t : Table K m) (s : State K) (tag pl : Bool) : SplitReplay.Tree (Units (count K)) m U :=
  fourReplyTree (t.second s.1 tag |>.getD false) (t.secondQuery s.1 s.2 tag pl)
    (fun tag' pl' => newEdge (t.secondAction s.1 s.2 tag pl tag' pl'))

private def groupedReply (t : Table K m) (s : State K) (tag : Bool) :
    SplitReplay.Tree (Units (count K)) m Bit :=
  match t.second s.1 tag with
  | none => .test (.leaf (newEdge (t.immediate s.1 s.2 tag false))) (.leaf (newEdge (t.immediate s.1 s.2 tag true)))
  | some _ => .test (middle t s tag false) (middle t s tag true)

private def groupedRow (t : Table K m) (s : State K) : SplitReplay.Tree (Units (count K)) m U :=
  .ask (t.label s.1) (t.query s.1 s.2) (groupedReply t s false) (groupedReply t s true)

private noncomputable def groupedStep (t : Table K m) : Obj P ⟶ Obj Y ⨿ Obj P :=
  unitsStep (fun i => groupedRow t (residualState i))

@[expose] noncomputable def bitStep (t : Table K m) : Obj B ⟶ Obj Y ⨿ Obj B :=
  freeDisp _ (freeRows (fun _ => Bit) (bitTree t))

private theorem reply_square (t : Table K m) (s : State K) (tag : Bool) :
    rowArrow (replyTree t s tag) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) =
      rowArrow (groupedReply t s tag) := by
  cases h : t.second s.1 tag with
  | none =>
    simp only [replyTree, groupedReply, h, test_arrow, sumDesc, Category.assoc, coprod.desc_comp, edge_square]
  | some op =>
    simp only [replyTree, groupedReply, h, SplitReplay.oldTree, test_arrow, sumDesc, Category.assoc,
      coprod.desc_comp, SplitReplay.request_square, middle]
    rfl

private theorem root_square (t : Table K m) :
    bitStep t ≫ coprod.map (𝟙 (Obj Y)) (regroup K) = regroup K ≫ groupedStep t := by
  apply SplitReplay.tag_ext (fun _ : Fin (K+1) => Bit)
  intro i
  apply SplitReplay.bit_ext
  intro q
  have root : bitTag i ≫ bitStep t = rowArrow (bitTree t i) := free_at _ _ _
  have sel : injectBit q ≫ rowArrow (bitTree t i) = rowArrow (requestTree t (i,q)) := by
    rw [bitTree, test_arrow]
    cases q
    · exact sumInl_sumDesc _ _
    · exact sumInr_sumDesc _ _
  have grp : unitTag (i,q) ≫ groupedStep t = rowArrow (groupedRow t (i,q)) := by
    exact (free_at (fun _ => U) _ (residualIndex (i,q))).trans (by rw [residualState_index])
  have first : rowArrow (requestTree t (i,q)) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) =
      rowArrow (groupedRow t (i,q)) := by
    simp only [requestTree, groupedRow, ask_arrow, Category.assoc, coprod.desc_comp, reply_square]
  rw [← Category.assoc (bitTag i), root, ← Category.assoc (injectBit q), sel, first, ← grp,
    ← SplitReplay.constructor_regroup]
  simp only [Category.assoc]

private noncomputable abbrev splitIso (K : Nat) := ClassMaps.packedSumIso (secondSize K) (rootSize K) U

private noncomputable abbrev toSum (K m : Nat) :=
  coprod.map (𝟙 (Obj (ResultTy m))) (splitIso K).hom

private noncomputable abbrev liftRoot (K m : Nat) :=
  coprod.map (𝟙 (Obj (ResultTy m)))
    (sumInr (Φ := Instr) (ClassMaps.Tags U (secondSize K)) (ClassMaps.Tags U (rootSize K)))

private noncomputable def midStep (t : Table K m) : Obj R ⟶ Obj Y ⨿ Obj P :=
  ClassMaps.packedDesc (fun i : Fin (secondSize K+1) =>
    rowArrow (middle t (secondState i).1 (secondState i).2.1 (secondState i).2.2))

private theorem midStep_at (t : Table K m) (j : Fin (secondSize K+1)) :
    posTag j ≫ midStep t = rowArrow (middle t (secondState j).1 (secondState j).2.1 (secondState j).2.2) :=
  ClassMaps.packedDesc_at _ j

private theorem route_outlined {A : Ty Empty} (a : OrderedExits.Leaf K m × Bool) :
    rowArrow (.leaf (A := A) (unitEdge (route (K := K) a))) ≫ toSum K m =
      rowArrow (.leaf (A := A) (newEdge a)) ≫ liftRoot K m := by
  rcases a with ⟨a,b⟩
  cases a with
  | exit j =>
    simp only [route, unitEdge, newEdge, SplitReplay.out_arrow, Category.assoc, coprod.inl_map, Category.id_comp]
  | jump j =>
    have h := SplitReplay.next_arrow (m := m) (A := A) (ClassMaps.atPos (X := U) (rootTag (K := K) (residualIndex (K := K) (j,b)))) .unit
    have h' := SplitReplay.next_arrow (m := m) (A := A) (ClassMaps.atPos (X := U) (residualIndex (K := K) (j,b))) .unit
    change rowArrow (.leaf (A := A) (Edge.next _ .unit)) ≫ _ = rowArrow (.leaf (A := A) (Edge.next _ .unit)) ≫ _
    rw [h, h']
    simp only [Category.assoc, coprod.inr_map]
    rw [← Category.assoc (posTag (rootTag (K := K) (residualIndex (K := K) (j,b)))),
      ClassMaps.packedSumIso_right (K := secondSize K) (L := rootSize K), Category.assoc]

private noncomputable def plug (t : Table K m) : Obj Y ⨿ Obj S ⟶ Obj Y ⨿ Obj P :=
  coprod.desc coprod.inl (sumDesc (midStep t) coprod.inr)

private theorem lift_plug (t : Table K m) : liftRoot K m ≫ plug t = 𝟙 _ := by
  apply coprod.hom_ext
  · simp only [plug, coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, Category.comp_id]
  · simp only [plug, coprod.inr_map_assoc, coprod.inr_desc, Category.comp_id, sumInr_sumDesc]

private theorem taken_middle (t : Table K m) (s : State K) (tag pl : Bool) :
    rowArrow (.leaf (A := U) (unitEdge (.jump (midTag (secondIndex s tag pl))) :
      Edge (Units (size K+1)) m)) ≫ (toSum K m ≫ plug t) =
      rowArrow (middle t s tag pl) := by
  rw [unitEdge, SplitReplay.next_arrow]
  change (dropUnit ≫ posTag (midTag (secondIndex s tag pl)) ≫ coprod.inr) ≫ _ = _
  simp only [plug, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc]
  rw [← Category.assoc (posTag (midTag (secondIndex s tag pl))), midTag,
    ClassMaps.packedSumIso_left (K := secondSize K) (L := rootSize K), Category.assoc, sumInl_sumDesc, midStep_at, secondState_index]
  exact SplitReplay.request_ignores_unit _ _ _

private theorem expanded_reply (t : Table K m) (s : State K) (tag : Bool) :
    rowArrow (SplitReplay.Tree.test
      (.leaf (unitEdge (t.rootAction s tag false))) (.leaf (unitEdge (t.rootAction s tag true)))) ≫
      (toSum K m ≫ plug t) = rowArrow (groupedReply t s tag) := by
  cases h : t.second s.1 tag with
  | none =>
    have leg (pl : Bool) : rowArrow (.leaf (A := U) (unitEdge (route (t.immediate s.1 s.2 tag pl)))) ≫
        (toSum K m ≫ plug t) = rowArrow (.leaf (newEdge (t.immediate s.1 s.2 tag pl))) := by
      rw [← Category.assoc, route_outlined, Category.assoc, lift_plug]
      exact Category.comp_id _
    simp only [groupedReply, Table.rootAction, h, test_arrow, sumDesc, Category.assoc, coprod.desc_comp, leg]
  | some op =>
    simp only [groupedReply, Table.rootAction, h, test_arrow, sumDesc, Category.assoc, coprod.desc_comp, taken_middle]

private noncomputable def expanded (t : Table K m) : Obj S ⟶ Obj Y ⨿ Obj S :=
  (splitIso K).inv ≫ graphStep t.residual ≫ toSum K m

private theorem selected_mid (t : Table K m) (j : Fin (secondSize K+1)) :
    posTag j ≫ sumInl R P ≫ expanded t = posTag j ≫ midStep t ≫ liftRoot K m := by
  unfold expanded
  rw [← Category.assoc (posTag j), ← ClassMaps.packedSumIso_left (K := secondSize K) (L := rootSize K)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, graphStep_at, ← Category.assoc, midStep_at]
  change rowArrow (unitRow t.residual (midTag j)) ≫ toSum K m = _
  simp only [unitRow, Table.residual, caseRow_mid, middle, fourReplyTree, ask_arrow, test_arrow,
    sumDesc, Category.assoc, coprod.desc_comp, route_outlined]

private theorem selected_root (t : Table K m) (j : Fin (count K)) :
    posTag j ≫ sumInr R P ≫ expanded t ≫ plug t = posTag j ≫ groupedStep t := by
  unfold expanded
  rw [← Category.assoc (posTag j), ← ClassMaps.packedSumIso_right (K := secondSize K) (L := rootSize K)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, graphStep_at]
  have step : posTag j ≫ groupedStep t = rowArrow (groupedRow t (residualState j)) := free_at _ _ _
  rw [step]
  change rowArrow (unitRow t.residual (rootTag j)) ≫ _ = _
  simp only [unitRow, Table.residual, caseRow_root, groupedRow, fourReplyTree, ask_arrow,
    Category.assoc, coprod.desc_comp, expanded_reply]

private theorem outline_step (t : Table K m) :
    iterate (groupedStep t) = sumInr R P ≫ iterate (expanded t) := by
  let tail := sumInr R P ≫ expanded t
  have head : sumInl R P ≫ expanded t = midStep t ≫ liftRoot K m := by
    apply ClassMaps.packed_ext
    intro j
    simpa only [Category.assoc] using selected_mid t j
  have joined : expanded t = sumDesc (midStep t ≫ liftRoot K m) tail := by
    rw [← head]
    exact (sumDesc_eta (expanded t)).symm
  have folded : tail ≫ plug t = groupedStep t := by
    apply ClassMaps.packed_ext
    intro j
    simpa only [tail, Category.assoc] using selected_root t j
  conv_lhs => rw [← folded, show plug t = coprod.desc coprod.inl (sumDesc (midStep t) coprod.inr) from rfl,
    iterate_outline]
  rw [← joined]

theorem entered_step (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    injectBit q ≫ bitTag i ≫ iterate (bitStep t) =
      posTag (rootEntry i q) ≫ iterate (graphStep t.residual) := by
  have regrouped : iterate (bitStep t) = regroup K ≫ iterate (groupedStep t) := by
    have h := iterate_uniformity_iso (iso K) (bitStep t)
    change iterate (bitStep t) = regroup K ≫
      iterate (ungroup K ≫ bitStep t ≫ coprod.map (𝟙 (Obj Y)) (regroup K)) at h
    rw [root_square, ← Category.assoc, SplitReplay.ungroup_regroup, Category.id_comp] at h
    exact h
  have rolled : iterate (graphStep t.residual) = (splitIso K).hom ≫ iterate (expanded t) :=
    iterate_uniformity_iso (splitIso K) _
  rw [regrouped, ← Category.assoc (bitTag i), ← Category.assoc (injectBit q),
    SplitReplay.constructor_regroup (i,q), outline_step t, rolled, ← Category.assoc, ← Category.assoc]
  unfold rootEntry rootTag
  rw [ClassMaps.packedSumIso_right (K := secondSize K) (L := rootSize K)]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
