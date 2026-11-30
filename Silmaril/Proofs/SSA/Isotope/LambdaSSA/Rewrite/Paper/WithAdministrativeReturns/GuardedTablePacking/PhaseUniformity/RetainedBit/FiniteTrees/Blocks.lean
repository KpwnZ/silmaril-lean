module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Specialize
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.UnitReadback
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Classes.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Bekic.Thms

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U Edge rowArrow fourReplyTree oldEdge newEdge choose dropUnit injectBit
  bitTag unitTag regroup ungroup iso freeRows free_at unitsStep ask_arrow test_arrow edge_square)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "B" => packedExitType (Bits (K+1))
local notation "P" => ClassMaps.Tags U (rootSize K)
local notation "W" t => ClassMaps.Tags U (workerSize t)

local notation "UnitObj" => Obj U

/-- A primitive followed by selection on both reply fields. -/
noncomputable def call {A : Ty Empty} {T : Paper.TypeCategory (τ := Ty Empty) Instr}
    (op q : Bool) (ff ft tf tt : UnitObj ⟶ T) : Obj A ⟶ T :=
  (choose q ≫ ofRegion (requestReply_typed op) ≫ (sumIso Bit Bit).hom) ≫
    coprod.desc (sumDesc ff ft) (sumDesc tf tt)

theorem call_comp {A : Ty Empty} {T Z : Paper.TypeCategory (τ := Ty Empty) Instr}
    (op q : Bool) (ff ft tf tt : UnitObj ⟶ T) (h : T ⟶ Z) :
    call (A := A) op q ff ft tf tt ≫ h =
      call op q (ff ≫ h) (ft ≫ h) (tf ≫ h) (tt ≫ h) := by
  simp only [call, sumDesc, Category.assoc, coprod.desc_comp]

theorem tree_ask {C : LCtx (Ty Empty)} {A : Ty Empty} (edge : Transfer K m → Edge C m)
    (op q : Bool) (a b c d : Plan K m) :
    rowArrow ((Plan.ask op q a b c d).tree (A := A) edge) =
      call op q (rowArrow (a.tree edge)) (rowArrow (b.tree edge))
        (rowArrow (c.tree edge)) (rowArrow (d.tree edge)) := by
  simp only [Plan.tree, call, ask_arrow, test_arrow]

abbrev unitTree (p : Plan K m) : SplitReplay.Tree (Units (count K)) m U :=
  p.tree (newEdge ∘ Transfer.action)

noncomputable def programsBitStep (p : Fin (K+1) → Program K m 0) : Obj B ⟶ Obj Y ⨿ Obj B :=
  freeDisp _ (freeRows (fun _ => Bit) (fun j => programTree (p j)))

noncomputable def programsUnitStep (p : Fin (K+1) → Program K m 0) : Obj P ⟶ Obj Y ⨿ Obj P :=
  unitsStep (fun j => unitTree ((p (residualState j).1).close (push emptyHistory (residualState j).2)))

noncomputable abbrev bitStep (t : Table K m) := programsBitStep t.program
noncomputable abbrev groupedStep (t : Table K m) := programsUnitStep t.program

private theorem plan_square (p : Plan K m) :
    rowArrow (p.tree (A := U) (oldEdge ∘ Transfer.action)) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) =
      rowArrow (unitTree p) := by
  induction p with
  | stop a => exact edge_square a.action
  | ask op q a b c d ha hb hc hd =>
    simp only [tree_ask, call_comp, ha, hb, hc, hd]

theorem programs_regroup_square (p : Fin (K+1) → Program K m 0) :
    programsBitStep p ≫ coprod.map (𝟙 (Obj Y)) (regroup K) = regroup K ≫ programsUnitStep p := by
  apply SplitReplay.tag_ext (fun _ : Fin (K+1) => Bit)
  intro i
  apply SplitReplay.bit_ext
  intro b
  have row : bitTag i ≫ programsBitStep p = rowArrow (programTree (p i)) := free_at _ _ _
  have selected : injectBit b ≫ rowArrow (programTree (p i)) =
      rowArrow (((p i).close (push emptyHistory b)).tree (A := U) (oldEdge ∘ Transfer.action)) := by
    rw [programTree, test_arrow]
    cases b
    · exact sumInl_sumDesc _ _
    · exact sumInr_sumDesc _ _
  have grouped : unitTag (i,b) ≫ programsUnitStep p =
      rowArrow (unitTree ((p i).close (push emptyHistory b))) := by
    exact (free_at (fun _ => U) _ (residualIndex (i,b))).trans (by rw [residualState_index])
  rw [← Category.assoc (bitTag i), row, ← Category.assoc (injectBit b), selected, plan_square, ← grouped,
    ← SplitReplay.constructor_regroup (i,b)]
  simp only [Category.assoc]

theorem regroup_square (t : Table K m) :
    bitStep t ≫ coprod.map (𝟙 (Obj Y)) (regroup K) = regroup K ≫ groupedStep t :=
  programs_regroup_square t.program

private theorem root_requests (t : Table K m) (j : Fin (count K)) :
    (t.root j).requests ⊆ t.requests :=
  fun _ h => List.mem_flatMap.2 ⟨t.root j, List.mem_ofFn.2 ⟨j,rfl⟩, h⟩

private theorem worker_index (t : Table K m) (p : Plan K m) (h : p ∈ t.requests) :
    t.worker (t.index p) = p := by
  simp only [Table.worker, Table.index, dite_eq_left h, List.get_eq_getElem, List.getElem_cons_succ]
  exact List.getElem_idxOf (x := p) (xs := t.requests) _

noncomputable abbrev residualEdge (a : Transfer K m) : UnitObj ⟶ Obj Y ⨿ Obj P :=
  rowArrow (.leaf (newEdge a.action))

noncomputable def routeArrow (t : Table K m) : Plan K m → (UnitObj ⟶ (Obj Y ⨿ Obj P) ⨿ Obj (W t))
  | .stop a => residualEdge a ≫ coprod.inl
  | p@(.ask ..) => dropUnit ≫ posTag (t.index p) ≫ coprod.inr

noncomputable def oneRow (t : Table K m) (p : Plan K m) : UnitObj ⟶ (Obj Y ⨿ Obj P) ⨿ Obj (W t) :=
  let (op,q,a) := p.header
  call op q (routeArrow t (a false false)) (routeArrow t (a false true))
    (routeArrow t (a true false)) (routeArrow t (a true true))

noncomputable def rootBlock (t : Table K m) : Obj P ⟶ (Obj Y ⨿ Obj P) ⨿ Obj (W t) :=
  ClassMaps.packedDesc (fun j => oneRow t (t.root j))

noncomputable def workerBlock (t : Table K m) : Obj (W t) ⟶ (Obj Y ⨿ Obj P) ⨿ Obj (W t) :=
  ClassMaps.packedDesc (fun j => oneRow t (t.worker j))

noncomputable def finish (t : Table K m) : (Obj Y ⨿ Obj P) ⨿ Obj (W t) ⟶ Obj Y ⨿ Obj P :=
  coprod.desc (𝟙 _) (iterate (workerBlock t))

/-- Each worker takes one request step. Its worker successors are
proper subtrees, so the fixpoint equation recovers the nested body
by structural induction. A transfer back to an original header is
an exit from this auxiliary iteration. -/
private theorem inline (t : Table K m) (p : Plan K m) (available : p.requests ⊆ t.requests) :
    routeArrow t p ≫ finish t = rowArrow (unitTree p) := by
  induction p with
  | stop a => simp only [routeArrow, finish, Category.assoc, coprod.inl_desc, Category.comp_id, Plan.tree, Function.comp_apply]
  | ask op q a b c d ha hb hc hd =>
    let p : Plan K m := .ask op q a b c d
    have mem : p ∈ t.requests := available (by simp [p, Plan.requests])
    have unfoldAt : posTag (t.index p) ≫ iterate (workerBlock t) = oneRow t p ≫ finish t := by
      conv_lhs => rw [iterate_fixpoint, ← Category.assoc]
      rw [show posTag (t.index p) ≫ workerBlock t = oneRow t (t.worker (t.index p)) from
        ClassMaps.packedDesc_at _ _, worker_index t p mem]
      rfl
    have ha' := ha (fun _ h => available (by simp [Plan.requests, h]))
    have hb' := hb (fun _ h => available (by simp [Plan.requests, h]))
    have hc' := hc (fun _ h => available (by simp [Plan.requests, h]))
    have hd' := hd (fun _ h => available (by simp [Plan.requests, h]))
    change (dropUnit ≫ posTag (t.index p) ≫ coprod.inr) ≫ finish t = _
    have enter : coprod.inr ≫ finish t = iterate (workerBlock t) := coprod.inr_desc _ _
    simp only [Category.assoc, enter, unfoldAt, p, oneRow, Plan.header, Bool.false_eq_true, ite_false, ite_true,
      call_comp, ha', hb', hc', hd', ← tree_ask]
    exact SplitReplay.ask_ignores_unit _ _ _ _

theorem inline_root (t : Table K m) : rootBlock t ≫ finish t = groupedStep t := by
  apply ClassMaps.packed_ext
  intro j
  rw [← Category.assoc, rootBlock, ClassMaps.packedDesc_at]
  have jstep : posTag j ≫ groupedStep t = rowArrow (unitTree (t.root j)) := free_at _ _ _
  rw [jstep]
  let shape := (t.program (residualState j).1).close (push emptyHistory (residualState j).2)
  have available : shape.requests ⊆ t.requests := root_requests t j
  change oneRow t shape ≫ finish t = rowArrow (unitTree shape)
  unfold shape Table.program at available ⊢
  simp only [Program.close] at available
  simp only [Program.close, oneRow, Plan.header, Bool.false_eq_true, ite_false, ite_true, call_comp, tree_ask]
  congr 1 <;> apply inline <;> intro s hs <;> apply available <;> simp [Plan.requests, hs]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
