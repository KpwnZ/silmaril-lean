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

private abbrev oldParams (K : Nat) : Fin (K+1) → Ty Empty := fun _ => Bit
private abbrev newParams (K : Nat) : Fin (count K) → Ty Empty := fun _ => U

private def unitEntry (i : Fin (K+1)) : Region Instr :=
  .case (.var 0) (.br (residualIndex (i,false)).val .unit) (.br (residualIndex (i,true)).val .unit)

private theorem old_entry_typed (i : Fin (K+1)) :
    ValueBranches [Bit] (.br i.val (.var 0) : Region Instr) (Bits (K+1) ++ Bits m) :=
  .br (at_header i) (.var (i := 0) rfl)

private theorem new_entry_typed (i : Fin (K+1)) :
    ValueBranches [Bit] (unitEntry i) (Units (count K) ++ Bits m) := by
  have leg (b : Bool) :
      At (Units (count K) ++ Bits m) (residualIndex (i,b)).val U :=
    (List.getElem?_append_left (by simpa only [List.length_ofFn] using (residualIndex (i,b)).isLt)).trans
      (SSA.FiniteSum.at_ofFn (newParams K) (residualIndex (i,b)))
  exact .case (.var (i := 0) rfl) (.br (leg false) .unit) (.br (leg true) .unit)

noncomputable def oldReadback (t : Table K m) (i : Fin (K+1)) :=
  packedReadbackRep (oldParams K) (tagExits_entry (oldParams K) (old_entry_typed (m := m) i))
    (tagExits_row (oldParams K) t.dispatch_typed)

noncomputable def newReadback (t : Table K m) (i : Fin (K+1)) :=
  packedReadbackRep (newParams K) (tagExits_entry (newParams K) (new_entry_typed (m := m) i))
    (tagExits_row (newParams K) (fun j => t.splitBlock_typed (residualState j)))

private theorem old_readback (t : Table K m) (i : Fin (K+1)) :
    ofRegion (oldReadback t i).property = bitTag i ≫ iterate (oldStep t) := by
  have hv := tag_value (SSA.FiniteSum.at_ofFn (oldParams K) i)
    (.var (i := 0) rfl : Tm.BranchValue [Bit] (.var 0 : Tm Instr) Bit)
  refine packedReadback_erase _ _ _ _ (uniform_row_cert _ (oldTree t) t.dispatch_typed (written_old t)) hv ?_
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

private abbrev Capt (K : Nat) := Silmaril.product Bit (New K)

private noncomputable def newEntryArrow (i : Fin (K+1)) (m : Nat) : Obj Bit ⟶ Obj (Silmaril.coprod (ResultTy m) (Capt K)) :=
  ofRegion (entry_route (newParams K) (tagExits_entry (newParams K) (new_entry_typed (m := m) i)))

private theorem new_readback_factor (t : Table K m) (i : Fin (K+1)) :
    ofRegion (newReadback t i).property = newEntryArrow i m ≫
      sumDesc (𝟙 (Obj Y)) (productSnd (Obj Bit) (Obj (New K)) ≫ iterate (newStep t)) := by
  let hb := tagExits_row (newParams K) (fun j => t.splitBlock_typed (residualState j))
  let he := tagExits_entry (newParams K) (new_entry_typed (m := m) i)
  let hd := (dispatcherRep Bit (Units (count K)) (orderedRow (newParams K) hb)).property
  let hi : ValueBranches [Y] (.br 0 (.var 0) : Region Instr) [Y] := .br rfl (.var rfl)
  let entered := entry_route (newParams K) he
  let branch := caseValueBranches hi (SyntacticCategory.iterateRegion_valueBranches hd)
  have shape : ofRegion (newReadback t i).property = newEntryArrow i m ≫ ofRegion branch :=
    (ofRegion_comp entered branch (seqValueBranches entered branch)).symm
  have loop : iterate (ofRegion hd ≫ (sumIso (Φ := Instr) Y (Capt K)).hom) =
      ofRegion (SyntacticCategory.iterateRegion_valueBranches hd) := by
    change iterateSum ((ofRegion hd ≫ (sumIso (Φ := Instr) Y (Capt K)).hom) ≫ (sumIso Y (Capt K)).inv) = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, iterateSum_ofRegion]
  have erase := dispatcherRep_iterate (Units (count K)) (orderedRow (newParams K) hb)
    (freeRows (newParams K) (newTree t))
    (uniform_row_cert (newParams K) (newTree t) (fun j => t.splitBlock_typed (residualState j)) (written_new t))
  rw [shape]
  unfold branch
  rw [← coprod_desc_ofRegion hi (SyntacticCategory.iterateRegion_valueBranches hd), ← loop, erase, ofRegion_id]
  rfl

private theorem new_entry_selected (i : Fin (K+1)) (b : Bool) :
    injectBit b ≫ newEntryArrow i m =
      emit (D := Capt K) (.pair (constructorBit_value b (.var (i := 0) rfl))
        (tag_value (SSA.FiniteSum.at_ofFn (newParams K) (residualIndex (i,b))) .unit)) ≫ sumInr Y (Capt K) := by
  let dense (q : Bool) : Tm Instr := packedExitArg (residualIndex (i,q)).val .unit
  have denseValue (q : Bool) {Γ : VCtx (Ty Empty)} :
      Tm.BranchValue Γ (dense q) (New K) :=
    tag_value (SSA.FiniteSum.at_ofFn (newParams K) (residualIndex (i,q))) .unit
  let arm (q : Bool) : Region Instr := .br 0 (.inr (.pair (.var 1) (dense q)))
  have arm_typed (q : Bool) :
      ValueBranches [U, Bit] (arm q) [Silmaril.coprod Y (Capt K)] :=
    .br rfl (.inr (.pair (.var (i := 1) rfl) (denseValue q)))
  have shape : (unitEntry i).lsubst (tagExits (count K)) = unitEntry i := by
    unfold unitEntry
    simp only [Region.lsubst, lift_tag]
    rw [tagExits_local (residualIndex (i,false)).isLt, tagExits_local (residualIndex (i,true)).isLt]
    rfl
  have routed : (unitEntry i).lsubst (carryExit 0 (count K)) = .case (.var 0) (arm false) (arm true) := by
    unfold unitEntry arm dense
    simp [Region.lsubst, liftLSubstVars, carryExit, Region.renameVars, Region.substVars,
      Tm.rename, Tm.subst, Tm.singleSubst, Tm.consSubst, lift]
  have arrow : newEntryArrow i m = ofRegion (.case (.var (i := 0) rfl) (arm_typed false) (arm_typed true)) := by
    unfold newEntryArrow
    apply (ofRegion_eq_iff _ _).2
    change Paper.Eqv [Bit] (((unitEntry i).lsubst (tagExits (count K))).lsubst (carryExit 0 (count K))) _ _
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
  let hpair : Tm.BranchValue [U] (.pair (constructorBit b (.var 0)) (dense b)) (Capt K) :=
    .pair (constructorBit_value b (.var (i := 0) rfl)) (denseValue b)
  have br := branch_inr_arrow (A := Y) hpair
  change emit (Tm.BranchValue.inr hpair) = emit hpair ≫ sumInr Y (Capt K) at br
  change _ = emit hpair ≫ sumInr Y (Capt K)
  rw [← br]
  unfold emit
  have entry := ValueBranches.case (.var (i := 0) rfl) (arm_typed false) (arm_typed true)
  let brBit : ValueBranches [U] (.br 0 (constructorBit b (.var 0)) : Region Instr) [Bit] :=
    .br rfl (constructorBit_value b (.var (i := 0) rfl))
  rw [ofRegion_comp brBit entry (seqValueBranches brBit entry)]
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
        [Silmaril.coprod Y (Capt K)] :=
    .br rfl (.inr (.pair (constructorBit_value b (.var (i := 1) rfl)).hasType (denseValue q).hasType))
  cases b
  · refine .cfgEta (.native (.trans (.base (.caseInl (.var (i := 0) rfl) (arm'_typed false) (arm'_typed true))) ?_))
    simpa [Region.substVars, Tm.subst, Tm.singleSubst, Tm.consSubst, subst_dense, constructorBit] using
      SubstitutionEquiv.letValue (.var (i := 0) rfl) (arm'_typed false)
  · refine .cfgEta (.native (.trans (.base (.caseInr (.var (i := 0) rfl) (arm'_typed false) (arm'_typed true))) ?_))
    simpa [Region.substVars, Tm.subst, Tm.singleSubst, Tm.consSubst, subst_dense, constructorBit] using
      SubstitutionEquiv.letValue (.var (i := 0) rfl) (arm'_typed true)

private theorem drop_entry (i : Fin (K+1)) (b : Bool) :
    emit (D := Capt K) (.pair (constructorBit_value b (.var (i := 0) rfl))
      (tag_value (SSA.FiniteSum.at_ofFn (newParams K) (residualIndex (i,b))) .unit)) ≫
      productSnd (Obj Bit) (Obj (New K)) = dropUnit ≫ unitTag (i,b) := by
  let h := tag_value (SSA.FiniteSum.at_ofFn (newParams K) (residualIndex (i,b)))
    (.unit : Tm.BranchValue [U] (.unit : Tm Instr) U)
  have tagEq : emit h = dropUnit ≫ unitTag (i,b) :=
    emit_tag (SSA.FiniteSum.at_ofFn (newParams K) (residualIndex (i,b))) (.unit : Tm.BranchValue [U] (.unit : Tm Instr) U)
  rw [← tagEq]
  unfold emit
  change _ ≫ ofRegion (productSndBranches Bit (New K)) = _
  let p : ValueBranches [U] (.br 0 (.pair (constructorBit b (.var 0))
      (packedExitArg (residualIndex (i,b)).val .unit)) : Region Instr) [Capt K] :=
    .br rfl (.pair (constructorBit_value b (.var (i := 0) rfl)) h)
  let fstDrop := productSndBranches (Φ := Instr) Bit (New K)
  rw [ofRegion_comp p fstDrop (seqValueBranches p fstDrop)]
  apply (ofRegion_eq_iff _ _).2
  exact .productBeta (.let₂Beta (constructorBit_value b (.var (i := 0) rfl)) h (.br rfl (.var (i := 0) rfl)))

private theorem new_iter_ignores_unit (t : Table K m) (s : State K) :
    dropUnit ≫ unitTag s ≫ iterate (newStep t) = unitTag s ≫ iterate (newStep t) := by
  let k := coprod.desc (𝟙 (Obj Y)) (iterate (newStep t))
  have unfolding : iterate (newStep t) = newStep t ≫ k := iterate_fixpoint (newStep t)
  calc
    _ = (dropUnit ≫ unitTag s ≫ newStep t) ≫ k := by
      simpa only [Category.assoc] using congrArg (fun f => dropUnit ≫ unitTag s ≫ f) unfolding
    _ = (unitTag s ≫ newStep t) ≫ k := congrArg (· ≫ k) (newStep_ignores_unit t s)
    _ = _ := by rw [Category.assoc, ← unfolding]

theorem literal_entry (t : Table K m) (i : Fin (K+1)) (b : Bool) :
    injectBit b ≫ ofRegion (newReadback t i).property = unitTag (i,b) ≫ iterate (newStep t) := by
  rw [new_readback_factor, ← Category.assoc, new_entry_selected, Category.assoc, sumInr_sumDesc,
    ← Category.assoc, drop_entry, Category.assoc, new_iter_ignores_unit]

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
  have r := WithGuardedTablePacking.retraction false (newParams K) (new_entry_typed (m := m) i)
    (fun j => t.splitBlock_typed (residualState j))
  have eq := (ofRegion_eq_iff _ _).1 (readbacks_eq t i)
  have dec : WithGuardedTablePacking.Eqv false [Bit]
      ((oldReadback t i).val.lsubst (fun _ => unpackExits (Bits m)))
      ((newReadback t i).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    .paper (.lsubstPost eq (oldReadback t i).property (newReadback t i).property
      (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType))
  exact expand.trans (l.trans (dec.trans r.symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay
