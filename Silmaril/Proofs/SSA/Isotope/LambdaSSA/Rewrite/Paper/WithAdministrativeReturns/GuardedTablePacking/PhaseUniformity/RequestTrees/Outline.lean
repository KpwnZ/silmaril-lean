module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Readback
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Outline.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Padding.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open CategoryTheory CategoryTheory.Limits
open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.TypeCategory
  (ofType ofRegion iterate sumIso sumInl sumInr sumDesc sumDesc_eta sumInl_sumDesc sumInr_sumDesc
    iterate_outline ofRegion_id coprod_desc_ofRegion)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (packedReadbackRep)

variable {K : Nat}

local notation "obj" => ofType (Φ := signature.Instr)
local notation "B" => obj Bit
local notation "P" => obj (BitTags K)
local notation "Q" => obj (Silmaril.coprod Bit (BitTags K))

private noncomputable def arrow (t : Tree K) : B ⟶ B ⨿ P :=
  ofRegion (free_typed t) ≫ (sumIso Bit (BitTags K)).hom

private noncomputable def ask (l : Bool) : B ⟶ B ⨿ B :=
  ofRegion (requestReply_typed l) ≫ (sumIso Bit Bit).hom

private theorem arrow_ask (l : Bool) (a b : Tree K) :
    arrow (.ask l a b) = ask l ≫ coprod.desc (arrow a) (arrow b) := by
  have written : requestBranches l a.free b.free = (Tree.ask l a b).free := by
    change Region.case _
      (((a.free.renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)))
      (((b.free.renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0))) = _
    rw [free_rename a _ rfl, free_rename a _ rfl, free_rename b _ rfl, free_rename b _ rfl,
      free_subst a (Tm.singleSubst (.var 0)) rfl, free_subst b (Tm.singleSubst (.var 0)) rfl]
    rfl
  have factored := requestBranches_factor l (free_typed a) (free_typed b)
  have typed := requestBranches_typed l (free_typed a) (free_typed b)
  have rwFree : ofRegion (free_typed (.ask l a b)) = ofRegion typed := by
    generalize_proofs ht
    apply (Paper.TypeCategory.ofRegion_eq_iff _ _).2
    exact written ▸ Paper.Eqv.refl typed.hasType
  unfold arrow ask
  rw [rwFree, factored, ← coprod_desc_ofRegion (free_typed a) (free_typed b)]
  simp [Category.assoc, coprod.desc_comp]

private noncomputable abbrev tag (i : Fin (K+1)) : B ⟶ P := ofRegion (bitTag_typed i)

private theorem arrow_exit : arrow (Tree.leaf (.exit : NLeaf K)) = coprod.inl := by
  unfold arrow
  rw [show ofRegion (free_typed (Tree.leaf (.exit : NLeaf K))) =
    ofRegion (.br rfl (.var (i := 0) rfl) :
      ValueBranches [Bit] (.br 0 (.var 0) : Region signature.Instr) [Bit]) ≫ sumInl Bit (BitTags K)
    from branch_inl_arrow (.var (i := 0) rfl)]
  simp only [sumInl, ofRegion_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem arrow_jump (i : Fin (K+1)) : arrow (Tree.leaf (.goto i)) = tag i ≫ coprod.inr := by
  unfold arrow
  rw [show ofRegion (free_typed (Tree.leaf (.goto i))) = tag i ≫ sumInr Bit (BitTags K)
    from branch_inr_arrow (bitTag_value i)]
  simp only [sumInr, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem tag_step (t : Table K) (i : Fin (K+1)) : tag i ≫ step t = arrow (t.row i) :=
  freeDisp_tag _ _ (atBit i)

private noncomputable def splitTags (k : Nat) : obj (BitTags (k+1)) ≅ obj (Silmaril.coprod Bit (BitTags k)) :=
  eqToIso (congrArg (ofType (Φ := signature.Instr)) (tags_succ_type (K := k)))

private theorem list_succ (K : Nat) :
    List.ofFn (fun _ : Fin (K+2) => Bit) = Bit :: List.ofFn (fun _ : Fin (K+1) => Bit) := by
  rw [List.ofFn_succ]

private theorem tag_list_cast {L M : LCtx (Ty Empty)} (e : L = M) {i : Nat} (h : At L i Bit) :
    ofRegion (tagAt_typed h) ≫ eqToHom (congrArg (fun L => obj (packedExitType L)) e) =
      ofRegion (tagAt_typed (e ▸ h)) := by
  subst M
  simp

private theorem split_zero : tag (K := K+1) 0 ≫ (splitTags K).hom = sumInl Bit (BitTags K) :=
  (tag_list_cast (list_succ K) (atBit 0)).trans tag_head

private theorem split_succ (i : Fin (K+1)) :
    tag i.succ ≫ (splitTags K).hom = tag i ≫ sumInr Bit (BitTags K) :=
  (tag_list_cast (list_succ K) (atBit i.succ)).trans (tag_tail (atBit i))

private theorem split_iter {R S : Ty Empty} (e : R = S) (f : obj R ⟶ B ⨿ obj R) :
    eqToHom (congrArg (ofType (Φ := signature.Instr)) e) ≫
      iterate (eqToHom (congrArg (ofType (Φ := signature.Instr)) e.symm) ≫
        f ≫ coprod.map (𝟙 _) (eqToHom (congrArg (ofType (Φ := signature.Instr)) e))) = iterate f := by
  subst S
  simp

private noncomputable def liftTail (k : Nat) : B ⨿ obj (BitTags k) ⟶ B ⨿ obj (Silmaril.coprod Bit (BitTags k)) :=
  coprod.map (𝟙 _) (sumInr Bit (BitTags k))

private noncomputable def toSplit (k : Nat) : B ⨿ obj (BitTags (k+1)) ⟶ B ⨿ obj (Silmaril.coprod Bit (BitTags k)) :=
  coprod.map (𝟙 _) (splitTags k).hom

private theorem rename_arrow (t : Tree K) :
    arrow (t.rename Fin.succ) ≫ toSplit K = arrow t ≫ liftTail K := by
  induction t with
  | leaf b =>
    cases b with
    | exit =>
      change arrow (Tree.leaf (.exit : NLeaf (K+1))) ≫ toSplit K =
        arrow (Tree.leaf (.exit : NLeaf K)) ≫ liftTail K
      simp only [arrow_exit, toSplit, liftTail, coprod.inl_map, Category.id_comp]
    | goto j =>
      change arrow (Tree.leaf (.goto j.succ)) ≫ toSplit K = arrow (Tree.leaf (.goto j)) ≫ liftTail K
      simp only [arrow_jump, toSplit, liftTail, Category.assoc, coprod.inr_map]
      rw [← Category.assoc, split_succ, Category.assoc]
  | ask l a b ha hb =>
    change arrow (.ask l (a.rename Fin.succ) (b.rename Fin.succ)) ≫ toSplit K = arrow (.ask l a b) ≫ liftTail K
    simp only [arrow_ask, Category.assoc, coprod.desc_comp, ha, hb]

private noncomputable def replaceFront (r : B ⟶ B ⨿ P) : B ⨿ Q ⟶ B ⨿ P :=
  coprod.desc coprod.inl (sumDesc r coprod.inr)

private theorem lift_replace (r : B ⟶ B ⨿ P) : liftTail K ≫ replaceFront r = 𝟙 _ := by
  apply coprod.hom_ext
  · simp only [liftTail, replaceFront, coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, Category.comp_id]
  · simp only [liftTail, replaceFront, coprod.inr_map_assoc, coprod.inr_desc, Category.comp_id]
    exact sumInr_sumDesc r coprod.inr

private theorem front_jump (r : B ⟶ B ⨿ P) :
    arrow (Tree.leaf (.goto (0 : Fin (K+2)))) ≫ toSplit K ≫ replaceFront r = r := by
  simp only [arrow_jump, toSplit, replaceFront, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc]
  rw [← Category.assoc, split_zero]
  exact sumInl_sumDesc r coprod.inr

private theorem step_expand (t : Table K) (i : Fin (K+1)) (tagged l : Bool) (a b : Tree K)
    (h : t.arm i tagged = .ask l a b) :
    tag t.start ≫ iterate (step t) =
      tag (t.outline i tagged l a b).start ≫ iterate (step (t.outline i tagged l a b)) := by
  let u := t.outline i tagged l a b
  let r := arrow (.ask l a b)
  let expanded : Q ⟶ B ⨿ Q := (splitTags K).inv ≫ step u ≫ toSplit K
  let rest : P ⟶ B ⨿ Q := sumInr Bit (BitTags K) ≫ expanded
  have head : sumInl Bit (BitTags K) ≫ expanded = r ≫ liftTail K := by
    unfold expanded
    rw [← split_zero (K := K)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, tag_step]
    exact rename_arrow (.ask l a b)
  have joined : expanded = sumDesc (r ≫ liftTail K) rest := by
    rw [← head]
    exact (sumDesc_eta expanded).symm
  have branch (j : Fin (K+1)) (flag : Bool) :
      arrow (u.arm j.succ flag) ≫ toSplit K ≫ replaceFront r = arrow (t.arm j flag) := by
    change arrow (if j = i ∧ flag = tagged then .leaf (.goto 0) else (t.arm j flag).rename Fin.succ) ≫
      toSplit K ≫ replaceFront r = _
    by_cases hit : j = i ∧ flag = tagged
    · rw [ite_eq_left hit, front_jump, hit.1, hit.2, h]
    · rw [ite_eq_right hit, ← Category.assoc, rename_arrow, Category.assoc, lift_replace, Category.comp_id]
  have row (j : Fin (K+1)) :
      arrow (u.row j.succ) ≫ toSplit K ≫ replaceFront r = arrow (t.row j) := by
    change arrow (.ask (t.label j) (u.arm j.succ false) (u.arm j.succ true)) ≫
      toSplit K ≫ replaceFront r = arrow (.ask (t.label j) (t.arm j false) (t.arm j true))
    simp only [arrow_ask, Category.assoc, coprod.desc_comp, branch]
  have step_eq : rest ≫ replaceFront r = step t := by
    apply tags_ext _
    intro j A hj
    obtain rfl := eq_of_atBit hj
    let idx : Fin (K+1) := ⟨j, lt_of_atBit hj⟩
    change tag idx ≫ (rest ≫ replaceFront r) = tag idx ≫ step t
    rw [tag_step]
    unfold rest expanded
    rw [← Category.assoc, ← Category.assoc, ← split_succ idx]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Category.assoc, tag_step]
    rw [Category.assoc]
    exact row idx
  have loop : iterate (step t) = sumInr Bit (BitTags K) ≫ iterate expanded := by
    rw [← step_eq, show replaceFront r = coprod.desc coprod.inl (sumDesc r coprod.inr) from rfl,
      iterate_outline]
    change sumInr Bit (BitTags K) ≫ iterate (sumDesc (r ≫ liftTail K) rest) = _
    rw [← joined]
  rw [loop, ← Category.assoc, ← split_succ t.start, Category.assoc]
  change tag t.start.succ ≫ ((splitTags K).hom ≫ iterate expanded) = _
  have commute : (splitTags K).hom ≫ iterate expanded = iterate (step u) :=
    split_iter (tags_succ_type (K := K)) (step u)
  rw [commute]
  rfl

theorem outline_replay_proof (t : Table K) (i : Fin (K+1)) (tagged l : Bool) (a b : Tree K)
    (h : t.arm i tagged = .ask l a b) :
    WithGuardedTablePacking.Eqv false [Bit] t.source (t.outline i tagged l a b).source [Bit] := by
  let u := t.outline i tagged l a b
  refine (pack false _ t.entry_typed t.blocks_typed).trans
    ((Paper.Extension.Eqv.paper ?_).trans (pack false _ u.entry_typed u.blocks_typed).symm)
  apply (Paper.TypeCategory.ofRegion_eq_iff
    (packedReadbackRep _ t.entry_typed t.blocks_typed).property
    (packedReadbackRep _ u.entry_typed u.blocks_typed).property).1
  rw [readback_proof, readback_proof]
  exact step_expand t i tagged l a b h

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
