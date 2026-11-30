module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Dispatch
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Classes.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay

open CategoryTheory CategoryTheory.Limits
open Silmaril.DeBruijn (lift)
open CfgEta.TypeCategory (seqValueBranches caseValueBranches whiskerLeftRegion_typed productSndBranches)
open Paper.TypeCategory
open Paper.TypeCategory.Projection (productSnd)
open Paper.WithCaseBind.BitQuery (constructorBit constructorBit_value)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (carryExit entry_route orderedRow packedReadbackRep dispatcherRep)
open OrderedExits (Bits ResultTy)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m n : Nat}
set_option backward.isDefEq.respectTransparency false

local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m

private theorem uniform_row_cert (R : Fin n → Ty Empty)
    (rows : ∀ j, Tree (List.ofFn R) m (R j)) {blocks : Fin n → Region Instr}
    (hb : ∀ j, ValueBranches [R j,Bit] (blocks j) (List.ofFn R ++ Bits m))
    (hw : ∀ j, (rows j).written = blocks j)
    (j : Fin (List.ofFn R).length) :
    ofRegion (orderedRow R (tagExits_row R hb) j).property =
      ofRegion (seqValueBranches (whiskerLeftRegion_typed Bit ((freeRows R rows) (atGet _ j)).property)
        (dropCase_typed (X := Bit) (B := Y) (A := packedExitType (List.ofFn R)))) := by
  apply (ofRegion_eq_iff _ _).2
  let i : Fin n := ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩
  have hr : (blocks i).lsubst (liftLSubstVars (tagExits n)) = (rows i).packed := by
    rw [← hw i, lift_tag]
    simpa only [List.length_ofFn] using (rows i).pack_written
  have ht : R i = (List.ofFn R).get j :=
    Option.some.inj ((SSA.FiniteSum.at_ofFn R i).symm.trans (atGet _ j))
  have eq := row_lift (rows i)
  rw [List.length_ofFn] at eq
  change Paper.Eqv _
    (Paper.RetainedLet.unpackBody (((blocks i).lsubst (liftLSubstVars (tagExits n))).lsubst (carryExit 1 n)))
    (seqRegion (CfgEta.TypeCategory.whiskerLeftRegion (rows i).free) dropCase) _
  rw [hr, ← ht]
  exact eq.symm

abbrev oldParams (K : Nat) : Fin (K+1) → Ty Empty := fun _ => Bit
abbrev unitParams (n : Nat) : Fin n → Ty Empty := fun _ => U

@[expose] def unitEntry (entry : Bool → Fin n) : Region Instr :=
  .case (.var 0) (.br (entry false).val .unit) (.br (entry true).val .unit)

theorem old_entry_typed (i : Fin (K+1)) :
    ValueBranches [Bit] (.br i.val (.var 0) : Region Instr) (Bits (K+1) ++ Bits m) :=
  .br (at_header i) (.var (i := 0) rfl)

theorem new_entry_typed (entry : Bool → Fin n) :
    ValueBranches [Bit] (unitEntry entry) (Units n ++ Bits m) := by
  have leg (b : Bool) : At (Units n ++ Bits m) (entry b).val U :=
    (List.getElem?_append_left (by simpa only [List.length_ofFn] using (entry b).isLt)).trans
      (SSA.FiniteSum.at_ofFn (unitParams n) (entry b))
  exact .case (.var (i := 0) rfl) (.br (leg false) .unit) (.br (leg true) .unit)

@[expose] noncomputable def bitsReadback (i : Fin (K+1)) {blocks : Fin (K+1) → Region Instr}
    (hb : ∀ j, ValueBranches [Bit,Bit] (blocks j) (Bits (K+1) ++ Bits m)) :=
  packedReadbackRep (oldParams K) (tagExits_entry (oldParams K) (old_entry_typed (m := m) i))
    (tagExits_row (oldParams K) hb)

noncomputable def oldReadback (t : Table K m) (i : Fin (K+1)) :=
  bitsReadback i t.dispatch_typed

@[expose] noncomputable def unitsReadbackFor {entry : Region Instr}
    (he : ValueBranches [Bit] entry (Units n ++ Bits m)) {blocks : Fin n → Region Instr}
    (hb : ∀ j, ValueBranches [U,Bit] (blocks j) (Units n ++ Bits m)) :=
  packedReadbackRep (unitParams n) (tagExits_entry (unitParams n) he) (tagExits_row (unitParams n) hb)

@[expose] noncomputable def unitsReadback (entry : Bool → Fin n) {blocks : Fin n → Region Instr}
    (hb : ∀ j, ValueBranches [U,Bit] (blocks j) (Units n ++ Bits m)) :=
  unitsReadbackFor (new_entry_typed (m := m) entry) hb

noncomputable def newReadback (t : Table K m) (i : Fin (K+1)) :=
  unitsReadback (fun q => residualIndex (i,q)) (fun j => t.splitBlock_typed (residualState j))

theorem literal_bits_entry (i : Fin (K+1)) (rows : Fin (K+1) → Tree (Bits (K+1)) m Bit)
    {blocks : Fin (K+1) → Region Instr}
    (hb : ∀ j, ValueBranches [Bit,Bit] (blocks j) (Bits (K+1) ++ Bits m))
    (written : ∀ j, (rows j).written = blocks j) :
    ofRegion (bitsReadback i hb).property =
      bitTag i ≫ iterate (freeDisp _ (freeRows (oldParams K) rows)) := by
  have hv := tag_value (SSA.FiniteSum.at_ofFn (oldParams K) i)
    (.var (i := 0) rfl : Tm.BranchValue [Bit] (.var 0 : Tm Instr) Bit)
  refine packedReadback_erase _ _ _ _ (uniform_row_cert _ rows hb written) hv ?_
  apply (ofRegion_eq_iff _ _).2
  have shape : (Region.br i.val (.var 0) : Region Instr).lsubst (tagExits (K+1)) =
      .br i.val (.var 0) := by
    rw [Region.lsubst, tagExits_local i.isLt]
    rfl
  change Paper.Eqv [Bit] (((Region.br i.val (.var 0) : Region Instr).lsubst (tagExits (K+1))).lsubst (carryExit 0 (K+1)))
    (.br 0 (.inr (.pair (.var 0) (packedExitArg i.val (.var 0))))) _
  rw [shape, Region.lsubst, carryExit_block 0 i]
  have h : (packedExitArg i.val (.var 0) : Tm Instr).subst (Tm.singleSubst (.var 0)) = packedExitArg i.val (.var 0) :=
    packedExitArg_subst_var0 i.val _ rfl
  change Paper.Eqv [Bit] (.br 0 (.inr (.pair (.var 0)
      ((packedExitArg i.val (.var 0)).subst (Tm.singleSubst (.var 0)))))) _ _
  rw [h]
  exact .refl (.br rfl (.inr (.pair (.var (i := 0) rfl) hv.hasType)))

private theorem old_readback (t : Table K m) (i : Fin (K+1)) :
    ofRegion (oldReadback t i).property = bitTag i ≫ iterate (oldStep t) :=
  literal_bits_entry i (oldTree t) t.dispatch_typed (written_old t)

abbrev Capt (n : Nat) := Silmaril.product Bit (packedExitType (Units n))

private noncomputable def newEntryArrow (entry : Bool → Fin n) (m : Nat) :
    Obj Bit ⟶ Obj (Silmaril.coprod (ResultTy m) (Capt n)) :=
  ofRegion (entry_route (unitParams n) (tagExits_entry (unitParams n) (new_entry_typed (m := m) entry)))

theorem units_readback_factor {entry : Region Instr}
    (he : ValueBranches [Bit] entry (Units n ++ Bits m))
    (rows : Fin n → Tree (Units n) m U) {blocks : Fin n → Region Instr}
    (hblocks : ∀ j, ValueBranches [U,Bit] (blocks j) (Units n ++ Bits m))
    (written : ∀ j, (rows j).written = blocks j) :
    ofRegion (unitsReadbackFor he hblocks).property =
      ofRegion (entry_route (unitParams n) (tagExits_entry (unitParams n) he)) ≫
      sumDesc (𝟙 (Obj Y)) (productSnd (Obj Bit) (Obj (packedExitType (Units n))) ≫ iterate (unitsStep rows)) := by
  let hb := tagExits_row (unitParams n) hblocks
  let hp := tagExits_entry (unitParams n) he
  let hd := (dispatcherRep Bit (Units n) (orderedRow (unitParams n) hb)).property
  let hi : ValueBranches [Y] (.br 0 (.var 0) : Region Instr) [Y] := .br rfl (.var rfl)
  let entered := entry_route (unitParams n) hp
  let branch := caseValueBranches hi (SyntacticCategory.iterateRegion_valueBranches hd)
  have shape : ofRegion (unitsReadbackFor he hblocks).property =
      ofRegion (entry_route (unitParams n) (tagExits_entry (unitParams n) he)) ≫ ofRegion branch :=
    (ofRegion_comp entered branch (seqValueBranches entered branch)).symm
  have loop : iterate (ofRegion hd ≫ (sumIso (Φ := Instr) Y (Capt n)).hom) =
      ofRegion (SyntacticCategory.iterateRegion_valueBranches hd) := by
    change iterateSum ((ofRegion hd ≫ (sumIso (Φ := Instr) Y (Capt n)).hom) ≫ (sumIso Y (Capt n)).inv) = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, iterateSum_ofRegion]
  have erase := dispatcherRep_iterate (Units n) (orderedRow (unitParams n) hb)
    (freeRows (unitParams n) rows) (uniform_row_cert (unitParams n) rows hblocks written)
  rw [shape]
  unfold branch
  rw [← coprod_desc_ofRegion hi (SyntacticCategory.iterateRegion_valueBranches hd), ← loop, erase, ofRegion_id]
  rfl

private theorem new_entry_selected (entry : Bool → Fin n) (b : Bool) :
    injectBit b ≫ newEntryArrow entry m =
      emit (D := Capt n) (.pair (constructorBit_value b (.var (i := 0) rfl))
        (tag_value (SSA.FiniteSum.at_ofFn (unitParams n) (entry b)) .unit)) ≫ sumInr Y (Capt n) := by
  let dense (q : Bool) : Tm Instr := packedExitArg (entry q).val .unit
  have denseValue (q : Bool) {Γ : VCtx (Ty Empty)} :
      Tm.BranchValue Γ (dense q) (packedExitType (Units n)) :=
    tag_value (SSA.FiniteSum.at_ofFn (unitParams n) (entry q)) .unit
  let arm (q : Bool) : Region Instr := .br 0 (.inr (.pair (.var 1) (dense q)))
  have arm_typed (q : Bool) :
      ValueBranches [U, Bit] (arm q) [Silmaril.coprod Y (Capt n)] :=
    .br rfl (.inr (.pair (.var (i := 1) rfl) (denseValue q)))
  have shape : (unitEntry entry).lsubst (tagExits n) = unitEntry entry := by
    unfold unitEntry
    simp only [Region.lsubst, lift_tag]
    rw [tagExits_local (entry false).isLt, tagExits_local (entry true).isLt]
    rfl
  have routed : (unitEntry entry).lsubst (carryExit 0 n) = .case (.var 0) (arm false) (arm true) := by
    unfold unitEntry arm dense
    simp [Region.lsubst, liftLSubstVars, carryExit, Region.renameVars, Region.substVars,
      Tm.rename, Tm.subst, Tm.singleSubst, Tm.consSubst, lift]
  have arrow : newEntryArrow entry m = ofRegion (.case (.var (i := 0) rfl) (arm_typed false) (arm_typed true)) := by
    unfold newEntryArrow
    apply (ofRegion_eq_iff _ _).2
    change Paper.Eqv [Bit] (((unitEntry entry).lsubst (tagExits n)).lsubst (carryExit 0 n)) _ _
    rw [shape, routed]
    exact .refl (.case (.var (i := 0) rfl) (arm_typed false).hasType (arm_typed true).hasType)
  have input : injectBit b = emit (constructorBit_value b (.var (i := 0) rfl) :
      Tm.BranchValue [U] (constructorBit b (.var 0) : Tm Instr) Bit) := by
    let idUnit : Tm.BranchValue [U] (.var 0 : Tm Instr) U := .var (i := 0) rfl
    cases b
    · have h := branch_inl_arrow (B := U) idUnit
      rw [ofRegion_id, Category.id_comp] at h
      exact h.symm
    · have h := branch_inr_arrow (A := U) idUnit
      rw [ofRegion_id, Category.id_comp] at h
      exact h.symm
  rw [input, arrow]
  let hpair : Tm.BranchValue [U] (.pair (constructorBit b (.var 0)) (dense b)) (Capt n) :=
    .pair (constructorBit_value b (.var (i := 0) rfl)) (denseValue b)
  have br := branch_inr_arrow (A := Y) hpair
  change emit (Tm.BranchValue.inr hpair) = emit hpair ≫ sumInr Y (Capt n) at br
  change _ = emit hpair ≫ sumInr Y (Capt n)
  rw [← br]
  unfold emit
  have branches := ValueBranches.case (.var (i := 0) rfl) (arm_typed false) (arm_typed true)
  let brBit : ValueBranches [U] (.br 0 (constructorBit b (.var 0)) : Region Instr) [Bit] :=
    .br rfl (constructorBit_value b (.var (i := 0) rfl))
  rw [ofRegion_comp brBit branches (seqValueBranches brBit branches)]
  apply (ofRegion_eq_iff _ _).2
  have subst_dense (q : Bool) (θ : Nat → Tm Instr) : (dense q).subst θ = dense q := by
    simp [dense, Tm.subst]
  have h (q : Bool) :
      (arm q).substVars (Tm.liftSubst (Tm.singleSubst (constructorBit b (.var 0)))) =
        .br 0 (.inr (.pair (constructorBit b (.var 1)) (dense q))) := by
    cases b <;> simp [arm, Region.substVars, Tm.subst, subst_dense, Tm.liftSubst, Tm.singleSubst,
      Tm.consSubst, constructorBit, Tm.rename]
  have ren : (Region.case (.var 0) (arm false) (arm true)).renameVars (lift Nat.succ) =
      .case (.var 0) (arm false) (arm true) := by
    simp [arm, dense, Region.renameVars, Tm.rename, lift]
  change Paper.Eqv [U] (((Region.case (.var 0) (arm false) (arm true)).renameVars (lift Nat.succ)).substVars
    (Tm.singleSubst (constructorBit b (.var 0)))) _ _
  rw [ren]
  change Paper.Eqv [U] (.case (constructorBit b (.var 0))
    ((arm false).substVars (Tm.liftSubst (Tm.singleSubst (constructorBit b (.var 0)))))
    ((arm true).substVars (Tm.liftSubst (Tm.singleSubst (constructorBit b (.var 0)))))) _ _
  rw [h, h]
  have arm'_typed (q : Bool) :
      HasType [U,U] (.br 0 (.inr (.pair (constructorBit b (.var 1)) (dense q))) : Region Instr)
        [Silmaril.coprod Y (Capt n)] :=
    .br rfl (.inr (.pair (constructorBit_value b (.var (i := 1) rfl)).hasType (denseValue q).hasType))
  cases b
  · refine .cfgEta (.native (.trans (.base (.caseInl (.var (i := 0) rfl) (arm'_typed false) (arm'_typed true))) ?_))
    simpa [Region.substVars, Tm.subst, Tm.singleSubst, Tm.consSubst, subst_dense, constructorBit] using
      SubstitutionEquiv.letValue (.var (i := 0) rfl) (arm'_typed false)
  · refine .cfgEta (.native (.trans (.base (.caseInr (.var (i := 0) rfl) (arm'_typed false) (arm'_typed true))) ?_))
    simpa [Region.substVars, Tm.subst, Tm.singleSubst, Tm.consSubst, subst_dense, constructorBit] using
      SubstitutionEquiv.letValue (.var (i := 0) rfl) (arm'_typed true)

theorem drop_entry (entry : Bool → Fin n) (b : Bool) :
    emit (D := Capt n) (.pair (constructorBit_value b (.var (i := 0) rfl))
      (tag_value (SSA.FiniteSum.at_ofFn (unitParams n) (entry b)) .unit)) ≫
      productSnd (Obj Bit) (Obj (packedExitType (Units n))) = dropUnit ≫ tag (unitParams n) (entry b) := by
  let h := tag_value (SSA.FiniteSum.at_ofFn (unitParams n) (entry b))
    (.unit : Tm.BranchValue [U] (.unit : Tm Instr) U)
  have tagEq : emit h = dropUnit ≫ tag (unitParams n) (entry b) :=
    emit_tag (SSA.FiniteSum.at_ofFn (unitParams n) (entry b)) (.unit : Tm.BranchValue [U] (.unit : Tm Instr) U)
  rw [← tagEq]
  unfold emit
  change _ ≫ ofRegion (productSndBranches Bit (packedExitType (Units n))) = _
  let p : ValueBranches [U] (.br 0 (.pair (constructorBit b (.var 0))
      (packedExitArg (entry b).val .unit)) : Region Instr) [Capt n] :=
    .br rfl (.pair (constructorBit_value b (.var (i := 0) rfl)) h)
  let fstDrop := productSndBranches (Φ := Instr) Bit (packedExitType (Units n))
  rw [ofRegion_comp p fstDrop (seqValueBranches p fstDrop)]
  apply (ofRegion_eq_iff _ _).2
  exact .productBeta (.let₂Beta (constructorBit_value b (.var (i := 0) rfl)) h (.br rfl (.var (i := 0) rfl)))

theorem literal_units_entry (entry : Bool → Fin n)
    (rows : Fin n → Tree (Units n) m U) {blocks : Fin n → Region Instr}
    (hb : ∀ j, ValueBranches [U,Bit] (blocks j) (Units n ++ Bits m))
    (written : ∀ j, (rows j).written = blocks j)
    (b : Bool) (ignoreUnit : dropUnit ≫ tag (unitParams n) (entry b) ≫ unitsStep rows =
      tag (unitParams n) (entry b) ≫ unitsStep rows) :
    injectBit b ≫ ofRegion (unitsReadback entry hb).property =
      tag (unitParams n) (entry b) ≫ iterate (unitsStep rows) := by
  rw [show ofRegion (unitsReadback entry hb).property = newEntryArrow entry m ≫ _ from
    units_readback_factor (new_entry_typed (m := m) entry) rows hb written, ← Category.assoc, new_entry_selected, Category.assoc, sumInr_sumDesc,
    ← Category.assoc, drop_entry, Category.assoc]
  let k := coprod.desc (𝟙 (Obj Y)) (iterate (unitsStep rows))
  have unfolding : iterate (unitsStep rows) = unitsStep rows ≫ k := iterate_fixpoint (unitsStep rows)
  calc
    _ = (dropUnit ≫ tag (unitParams n) (entry b) ≫ unitsStep rows) ≫ k := by
      simpa only [Category.assoc] using congrArg (fun f => dropUnit ≫ tag (unitParams n) (entry b) ≫ f) unfolding
    _ = (tag (unitParams n) (entry b) ≫ unitsStep rows) ≫ k := congrArg (· ≫ k) ignoreUnit
    _ = _ := by rw [Category.assoc, ← unfolding]

theorem literal_entry (t : Table K m) (i : Fin (K+1)) (b : Bool) :
    injectBit b ≫ ofRegion (newReadback t i).property = unitTag (i,b) ≫ iterate (newStep t) :=
  literal_units_entry _ (newTree t) _ (written_new t) b (newStep_ignores_unit t (i,b))

theorem readbacks_eq (t : Table K m) (i : Fin (K+1)) :
    ofRegion (oldReadback t i).property = ofRegion (newReadback t i).property := by
  have rolled : iterate (oldStep t) = regroup K ≫ iterate (newStep t) := by
    have h := iterate_uniformity_iso (iso K) (oldStep t)
    change iterate (oldStep t) =
      regroup K ≫ iterate (ungroup K ≫ oldStep t ≫ coprod.map (𝟙 (Obj Y)) (regroup K)) at h
    rw [dispatcher_square, ← Category.assoc, ungroup_regroup, Category.id_comp] at h
    exact h
  apply bit_ext
  intro b
  rw [old_readback, rolled, literal_entry]
  simpa only [Category.assoc] using congrArg (· ≫ iterate (newStep t)) (constructor_regroup (i,b))

theorem split_replay_proof (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.specialized i) (t.split i) (Bits m) := by
  let e := old_entry_typed (m := m) i
  let h := t.dispatch_typed
  have expand : WithGuardedTablePacking.Eqv false [Bit] (t.specialized i) (.cfg (.br i.val (.var 0)) (K+1) t.dispatch) (Bits m) := by
    refine .cfg (oldParams K) ?_ (fun j => .refl (h j).hasType)
    exact .paper (.cfgEta (.native (.caseValue (.var (i := 0) rfl)
      (.br (at_header i) (.var (i := 0) rfl)))))
  have l := WithGuardedTablePacking.retraction false (oldParams K) e h
  have r := WithGuardedTablePacking.retraction false (unitParams (count K)) (new_entry_typed (m := m) (fun q => residualIndex (i,q)))
    (fun j => t.splitBlock_typed (residualState j))
  have eq := (ofRegion_eq_iff _ _).1 (readbacks_eq t i)
  have dec : WithGuardedTablePacking.Eqv false [Bit]
      ((oldReadback t i).val.lsubst (fun _ => unpackExits (Bits m)))
      ((newReadback t i).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    .paper (.lsubstPost eq (oldReadback t i).property (newReadback t i).property
      (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType))
  exact expand.trans (l.trans (dec.trans r.symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay
