module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Blocks
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Bekic.Thms

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U rowArrow newEdge tag choose dropUnit unitTag regroup ungroup iso bitTag injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {V S K m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "R" => ClassMaps.Tags U (rootSize V)
local notation "P" => ClassMaps.Tags U (rootSize S)
local notation "B" => ClassMaps.Tags U (rootSize (lastHeader V S))
local notation "SumState" => Silmaril.coprod R P

private def splitIndex (t : Table V S m) (i : Fin (count (lastHeader V S))) :
    Fin (count V) ⊕ Fin (count S) :=
  let s := residualState i
  (t.layout.symm s.1).elim (fun j => .inl (residualIndex (j,s.2))) (fun j => .inr (residualIndex (j,s.2)))

private def mergeIndex (t : Table V S m) : Fin (count V) ⊕ Fin (count S) → Fin (count (lastHeader V S))
  | .inl j => residualIndex (t.layout (.inl (residualState j).1), (residualState j).2)
  | .inr j => residualIndex (t.layout (.inr (residualState j).1), (residualState j).2)

private theorem split_merge (t : Table V S m) (j : Fin (count V) ⊕ Fin (count S)) :
    splitIndex t (mergeIndex t j) = j := by
  cases j <;> simp [splitIndex, mergeIndex, residualState_index]

private theorem merge_split (t : Table V S m) (i : Fin (count (lastHeader V S))) :
    mergeIndex t (splitIndex t i) = i := by
  have h : ∃ s, residualState i = s := ⟨_,rfl⟩
  rcases h with ⟨⟨j,b⟩, e⟩
  have hi := residualIndex_state i
  rw [e] at hi
  cases h : t.layout.symm j with
  | inl k =>
    have hj := t.layout.apply_symm_apply j
    rw [h] at hj
    simpa only [splitIndex, e, h, Sum.elim_inl, mergeIndex, residualState_index, hj] using hi
  | inr k =>
    have hj := t.layout.apply_symm_apply j
    rw [h] at hj
    simpa only [splitIndex, e, h, Sum.elim_inr, mergeIndex, residualState_index, hj] using hi

private noncomputable def arm : (Fin (count V) ⊕ Fin (count S)) → (Obj U ⟶ Obj SumState)
  | .inl i => posTag i ≫ sumInl R P
  | .inr i => posTag i ≫ sumInr R P

private theorem sum_ext {T : Paper.TypeCategory (τ := Ty Empty) Instr} {f g : Obj SumState ⟶ T}
    (l : sumInl R P ≫ f = sumInl R P ≫ g) (r : sumInr R P ≫ f = sumInr R P ≫ g) : f = g :=
  (sumDesc_eta f).symm.trans ((congrArg₂ sumDesc l r).trans (sumDesc_eta g))

private noncomputable def partition (t : Table V S m) : Obj B ≅ Obj SumState where
  hom := ClassMaps.packedDesc (fun j => arm (splitIndex t j))
  inv := sumDesc (ClassMaps.packedDesc (fun j => posTag (mergeIndex t (.inl j))))
    (ClassMaps.packedDesc (fun j => posTag (mergeIndex t (.inr j))))
  hom_inv_id := by
    apply ClassMaps.packed_ext
    intro j
    rw [← Category.assoc, ClassMaps.packedDesc_at, Category.comp_id]
    have same := merge_split t j
    generalize e : splitIndex t j = i at same ⊢
    cases i with
    | inl i =>
      rw [arm, Category.assoc, sumInl_sumDesc, ClassMaps.packedDesc_at, same]
    | inr i =>
      rw [arm, Category.assoc, sumInr_sumDesc, ClassMaps.packedDesc_at, same]
  inv_hom_id := by
    apply sum_ext
    · rw [← Category.assoc, sumInl_sumDesc, Category.comp_id]
      apply ClassMaps.packed_ext
      intro i
      rw [← Category.assoc, ClassMaps.packedDesc_at, ClassMaps.packedDesc_at, split_merge]
      rfl
    · rw [← Category.assoc, sumInr_sumDesc, Category.comp_id]
      apply ClassMaps.packed_ext
      intro i
      rw [← Category.assoc, ClassMaps.packedDesc_at, ClassMaps.packedDesc_at, split_merge]
      rfl

private theorem visible_tag (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool)
    {j : Fin (V+1)} (h : t.layout.symm i = .inl j) :
    unitTag (i,b) ≫ (partition t).hom = unitTag (j,b) ≫ sumInl R P := by
  unfold partition
  rw [ClassMaps.packedDesc_at]
  simp only [splitIndex, residualState_index, h, Sum.elim_inl, arm]

private theorem silent_tag (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool)
    {j : Fin (S+1)} (h : t.layout.symm i = .inr j) :
    unitTag (i,b) ≫ (partition t).hom = unitTag (j,b) ≫ sumInr R P := by
  unfold partition
  rw [ClassMaps.packedDesc_at]
  simp only [splitIndex, residualState_index, h, Sum.elim_inr, arm]

abbrev leafRow (a : Transfer K m) : SplitReplay.Tree (Units (count K)) m U :=
  .leaf (newEdge a.action)

noncomputable abbrev resultArrow (a : Transfer V m) : Obj U ⟶ Obj Y ⨿ Obj R :=
  rowArrow (leafRow a)

private theorem leaf_exit (i : Fin m) (b : Bool) :
    rowArrow (leafRow (.exit i b : Transfer K m)) =
      choose b ≫ tag (fun _ : Fin m => Bit) i ≫ coprod.inl :=
  SplitReplay.out_arrow i b

private theorem leaf_jump (i : Fin (K+1)) (b : Bool) :
    rowArrow (leafRow (.jump i b : Transfer K m)) = dropUnit ≫ unitTag (i,b) ≫ coprod.inr :=
  SplitReplay.next_arrow (ClassMaps.atPos (X := U) (residualIndex (K := K) (i,b))) .unit

private noncomputable def move (t : Table V S m) :
    Transfer (lastHeader V S) m → (Obj U ⟶ (Obj Y ⨿ Obj R) ⨿ Obj P)
  | .exit i b => choose b ≫ tag (fun _ : Fin m => Bit) i ≫ coprod.inl ≫ coprod.inl
  | .jump i b => (t.layout.symm i).elim
      (fun j => dropUnit ≫ unitTag (j,b) ≫ coprod.inr ≫ coprod.inl)
      (fun j => dropUnit ≫ unitTag (j,b) ≫ coprod.inr)

private theorem move_square (t : Table V S m) (a : Transfer (lastHeader V S) m) :
    rowArrow (leafRow a) ≫ coprod.map (𝟙 (Obj Y)) (partition t).hom =
      move t a ≫ blockRoute R P Y := by
  cases a with
  | exit i b =>
    simp only [leaf_exit, move, blockRoute, Category.assoc, coprod.inl_desc, coprod.inl_map, Category.id_comp]
  | jump i b =>
    rw [leaf_jump]
    cases h : t.layout.symm i with
    | inl j =>
      simp only [move, h, Sum.elim_inl, blockRoute, Category.assoc, coprod.inl_desc, coprod.inr_map]
      rw [← Category.assoc (unitTag (i,b)), visible_tag t i b h, Category.assoc]
    | inr j =>
      simp only [move, h, Sum.elim_inr, blockRoute, Category.assoc, coprod.inr_desc, coprod.inr_map]
      rw [← Category.assoc (unitTag (i,b)), silent_tag t i b h, Category.assoc]

private noncomputable def planArrow {T : Paper.TypeCategory (τ := Ty Empty) Instr}
    (leaf : Transfer K m → (Obj U ⟶ T)) : Plan K m → (Obj U ⟶ T)
  | .stop a => leaf a
  | .ask op q a b c d => call op q (planArrow leaf a) (planArrow leaf b) (planArrow leaf c) (planArrow leaf d)

private theorem planArrow_comp {T Z : Paper.TypeCategory (τ := Ty Empty) Instr}
    (leaf : Transfer K m → (Obj U ⟶ T)) (p : Plan K m) (g : T ⟶ Z) :
    planArrow leaf p ≫ g = planArrow (fun a => leaf a ≫ g) p := by
  induction p with
  | stop a => rfl
  | ask op q a b c d ha hb hc hd => simp only [planArrow, call_comp, ha, hb, hc, hd]

private theorem tree_arrow (p : Plan K m) :
    rowArrow (unitTree p) = planArrow (fun a => rowArrow (leafRow a)) p := by
  induction p with
  | stop a => rfl
  | ask op q a b c d ha hb hc hd => simp only [tree_ask, planArrow, ha, hb, hc, hd]

private def request (t : Table V S m) (j : Fin (V+1)) : Program (lastHeader V S) m 0 :=
  .ask (t.opcode j) (t.query j) (t.left j) (t.right j)

private noncomputable def visibleBlock (t : Table V S m) : Obj R ⟶ (Obj Y ⨿ Obj R) ⨿ Obj P :=
  ClassMaps.packedDesc (fun j =>
    planArrow (move t) ((request t (residualState j).1).close (push emptyHistory (residualState j).2)))

private noncomputable def silentBlock (t : Table V S m) : Obj P ⟶ (Obj Y ⨿ Obj R) ⨿ Obj P :=
  ClassMaps.packedDesc (fun j => move t (t.silent (residualState j).1 (residualState j).2))

private theorem visible_at (t : Table V S m) (j : Fin (V+1)) (b : Bool) :
    unitTag (j,b) ≫ visibleBlock t =
      planArrow (move t) ((request t j).close (push emptyHistory b)) := by
  unfold visibleBlock
  rw [ClassMaps.packedDesc_at, residualState_index]

private theorem silent_at (t : Table V S m) (j : Fin (S+1)) (b : Bool) :
    unitTag (j,b) ≫ silentBlock t = move t (t.silent j b) := by
  unfold silentBlock
  rw [ClassMaps.packedDesc_at, residualState_index]

private noncomputable abbrev both (t : Table V S m) :=
  blockStep R P (visibleBlock t) (silentBlock t)

private theorem left_both (t : Table V S m) :
    sumInl R P ≫ both t = visibleBlock t ≫ blockRoute R P Y :=
  sumInl_sumDesc _ _

private theorem right_both (t : Table V S m) :
    sumInr R P ≫ both t = silentBlock t ≫ blockRoute R P Y :=
  sumInr_sumDesc _ _

private theorem packed_square (t : Table V S m) :
    programsUnitStep t.program ≫ coprod.map (𝟙 (Obj Y)) (partition t).hom =
      (partition t).hom ≫ both t := by
  apply ClassMaps.packed_ext
  intro j
  obtain ⟨s,rfl⟩ := (show Function.Surjective (residualIndex (K := lastHeader V S)) from
    fun i => ⟨residualState i, residualIndex_state i⟩) j
  rcases s with ⟨i,b⟩
  have step : unitTag (i,b) ≫ programsUnitStep t.program =
      rowArrow (unitTree ((t.program i).close (push emptyHistory b))) := by
    exact (SplitReplay.free_at (fun _ => U) _ (residualIndex (i,b))).trans (by rw [residualState_index])
  rw [← Category.assoc, step, ← Category.assoc, tree_arrow, planArrow_comp]
  have edge : (fun a => rowArrow (leafRow a) ≫ coprod.map (𝟙 (Obj Y)) (partition t).hom) =
      fun a => move t a ≫ blockRoute R P Y := funext (move_square t)
  rw [edge, ← planArrow_comp]
  cases h : t.layout.symm i with
  | inl k =>
    rw [visible_tag t i b h, Category.assoc, left_both, ← Category.assoc, visible_at]
    simp only [Table.program, h, Sum.elim_inl, request]
  | inr k =>
    rw [silent_tag t i b h, Category.assoc, right_both, ← Category.assoc, silent_at]
    simp only [Table.program, h, Sum.elim_inr, Program.close, planArrow]
    rfl

private noncomputable def finishSilent (t : Table V S m) : (Obj Y ⨿ Obj R) ⨿ Obj P ⟶ Obj Y ⨿ Obj R :=
  coprod.desc (𝟙 _) (iterate (silentBlock t))

private theorem result_ignores_unit (a : Transfer V m) :
    dropUnit ≫ resultArrow a = resultArrow a := by
  unfold resultArrow
  cases a with
  | exit e b =>
    rw [leaf_exit, SplitReplay.choose_eq]
    simp only [← Category.assoc, SplitReplay.dropUnit_idem]
  | jump j b =>
    rw [leaf_jump, ← Category.assoc dropUnit dropUnit, SplitReplay.dropUnit_idem]

private theorem chase_loop (t : Table V S m) (s : State S) :
    unitTag s ≫ iterate (silentBlock t) = resultArrow (t.chase s) := by
  induction s using (measure t.rank).wf.induction with
  | h s ih =>
    rw [iterate_fixpoint, ← Category.assoc, silent_at]
    change move t (t.silent s.1 s.2) ≫ finishSilent t = _
    rw [Table.chase]
    split <;> rename_i eq
    · simp only [eq, move, finishSilent, Category.assoc, coprod.inl_desc, Category.comp_id, leaf_exit]
      rfl
    · split <;> rename_i side
      · simp only [eq, move, side, Sum.elim_inl, finishSilent, Category.assoc, coprod.inl_desc, leaf_jump]
        exact congrArg (fun f => dropUnit ≫ unitTag _ ≫ f) (Category.comp_id _)
      · simp only [eq, move, side, Sum.elim_inr, finishSilent, Category.assoc, coprod.inr_desc]
        rw [ih _ (t.falls s _ _ _ eq side), result_ignores_unit]

private theorem resolve_move (t : Table V S m) (a : Transfer (lastHeader V S) m) :
    move t a ≫ finishSilent t = resultArrow (t.resolve a) := by
  cases a with
  | exit e b =>
    simp only [move, Table.resolve, finishSilent, Category.assoc, coprod.inl_desc, Category.comp_id, leaf_exit]
    rfl
  | jump i b =>
    cases e : t.layout.symm i with
    | inl j =>
      simp only [move, Table.resolve, e, Sum.elim_inl, finishSilent, Category.assoc, coprod.inl_desc, leaf_jump]
      exact congrArg (fun f => dropUnit ≫ unitTag (j,b) ≫ f) (Category.comp_id _)
    | inr j =>
      simp only [move, Table.resolve, e, Sum.elim_inr, finishSilent, Category.assoc, coprod.inr_desc]
      rw [chase_loop, result_ignores_unit]

private theorem resolved_program (t : Table V S m) {n : Nat}
    (p : Program (lastHeader V S) m n) (h : History (n+1)) :
    planArrow (fun a => resultArrow (t.resolve a)) (p.close h) =
      rowArrow (unitTree ((Program.mapTransfer t.resolve p).close h)) := by
  induction p with
  | stop a => rfl
  | ask op q l r hl hr =>
    simp only [Program.mapTransfer, Program.close, planArrow, tree_ask, hl, hr]

private theorem eliminate_silent (t : Table V S m) :
    visibleBlock t ≫ finishSilent t = groupedStep t.visible := by
  apply ClassMaps.packed_ext
  intro i
  obtain ⟨s,rfl⟩ := (show Function.Surjective (residualIndex (K := V)) from
    fun i => ⟨residualState i, residualIndex_state i⟩) i
  rcases s with ⟨j,b⟩
  rw [← Category.assoc, visible_at, planArrow_comp]
  have same : (fun a => move t a ≫ finishSilent t) = fun a => resultArrow (t.resolve a) :=
    funext (resolve_move t)
  rw [same, resolved_program]
  have visible : Program.mapTransfer t.resolve (request t j) = t.visible.program j := rfl
  rw [visible]
  exact ((SplitReplay.free_at (fun _ => U) _ (residualIndex (j,b))).trans (by rw [residualState_index])).symm

private theorem visible_ignores_unit (t : Table V S m) (j : Fin (V+1)) (b : Bool) :
    dropUnit ≫ unitTag (j,b) ≫ iterate (groupedStep t.visible) =
      unitTag (j,b) ≫ iterate (groupedStep t.visible) := by
  let f := groupedStep t.visible
  have step : unitTag (j,b) ≫ f = rowArrow (unitTree ((t.visible.program j).close (push emptyHistory b))) :=
    (SplitReplay.free_at (fun _ => U) _ (residualIndex (j,b))).trans (by rw [residualState_index])
  have discard : dropUnit ≫ (unitTag (j,b) ≫ f) = unitTag (j,b) ≫ f := by
    rw [step]
    exact SplitReplay.ask_ignores_unit _ _ _ _
  change dropUnit ≫ unitTag (j,b) ≫ iterate f = unitTag (j,b) ≫ iterate f
  rw [iterate_fixpoint f]
  simpa only [Category.assoc] using congrArg (· ≫ coprod.desc (𝟙 _) (iterate f)) discard

private theorem entered (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool) :
    unitTag (i,b) ≫ iterate (programsUnitStep t.program) =
      resultArrow (t.resolve (.jump i b)) ≫ coprod.desc (𝟙 (Obj Y)) (iterate (groupedStep t.visible)) := by
  have loop := iterate_uniformity_iso (partition t) (programsUnitStep t.program)
  rw [packed_square, Iso.inv_hom_id_assoc] at loop
  rw [loop, ← Category.assoc]
  have elim := iterate_blockStep R P (visibleBlock t) (silentBlock t)
  change (sumInl R P ≫ iterate (both t) = iterate (visibleBlock t ≫ finishSilent t)) ∧ _ at elim
  have vloop := elim.1
  rw [eliminate_silent] at vloop
  cases e : t.layout.symm i with
  | inl j =>
    rw [visible_tag t i b e, Category.assoc, vloop]
    simp only [Table.resolve, e, Sum.elim_inl, leaf_jump, Category.assoc, coprod.inr_desc]
    exact (visible_ignores_unit t j b).symm
  | inr j =>
    rw [silent_tag t i b e, Category.assoc, elim.2, vloop, ← Category.assoc, chase_loop]
    simp only [Table.resolve, e, Sum.elim_inr]

theorem entered_bits (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool) :
    injectBit b ≫ bitTag i ≫ iterate (programsBitStep t.program) =
      resultArrow (t.resolve (.jump i b)) ≫ coprod.desc (𝟙 (Obj Y)) (iterate (groupedStep t.visible)) := by
  have h := iterate_uniformity_iso (iso (lastHeader V S)) (programsBitStep t.program)
  change iterate (programsBitStep t.program) = regroup _ ≫
    iterate (ungroup _ ≫ programsBitStep t.program ≫ coprod.map (𝟙 (Obj Y)) (regroup _)) at h
  rw [programs_regroup_square, ← Category.assoc, SplitReplay.ungroup_regroup, Category.id_comp] at h
  rw [h, ← Category.assoc (bitTag i), ← Category.assoc (injectBit b), SplitReplay.constructor_regroup (i,b), entered]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
