module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Rows

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay

open CategoryTheory CategoryTheory.Limits
open Silmaril.DeBruijn (lift)
open CfgEta.TypeCategory (seqValueBranches caseValueBranches)
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {K m n : Nat} {L : LCtx (Ty Empty)}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "Y" => ResultTy m
local notation "P" => packedExitType L

def oldEdge : OrderedExits.Leaf K m × Bool → Edge (Bits (K+1)) m
  | (.jump j,b) => .next (SSA.FiniteSum.at_ofFn (fun _ => Bit) j) (.bit b)
  | (.exit i,b) => .out i b

def newEdge : OrderedExits.Leaf K m × Bool → Edge (Units (count K)) m
  | (.jump j,b) => .next (SSA.FiniteSum.at_ofFn (fun _ => U) (residualIndex (j,b))) .unit
  | (.exit i,b) => .out i b

def fourReplyTree {A : Ty Empty} (opcode query : Bool) (arm : Bool → Bool → Edge L m) : Tree L m A :=
  .ask opcode query
    (.test (.leaf (arm false false)) (.leaf (arm false true)))
    (.test (.leaf (arm true false)) (.leaf (arm true true)))

abbrev requestTree {A : Ty Empty} (t : Table K m)
    (edge : OrderedExits.Leaf K m × Bool → Edge L m) (s : State K) : Tree L m A :=
  fourReplyTree (t.label s.1) (t.query s.1 s.2) (fun tag pl => edge (t.action s.1 s.2 tag pl))

def oldTree (t : Table K m) (i : Fin (K+1)) : Tree (Bits (K+1)) m Bit :=
  .test (requestTree t oldEdge (i,false)) (requestTree t oldEdge (i,true))

def newTree (t : Table K m) (i : Fin (count K)) : Tree (Units (count K)) m U :=
  requestTree t newEdge (residualState i)

private theorem old_written (a : OrderedExits.Leaf K m × Bool) :
    (oldEdge a).written = transfer a := by
  rcases a with ⟨a,b⟩
  cases a <;> simp [oldEdge, Edge.written, transfer, OrderedExits.Leaf.index, Payload.term, Bits]

private theorem new_written (a : OrderedExits.Leaf K m × Bool) :
    (newEdge a).written = splitTransfer a := by
  rcases a with ⟨a,b⟩
  cases a <;> simp [newEdge, Edge.written, splitTransfer, Payload.term, Units, count, Nat.add_assoc]

theorem written_old (t : Table K m) (i : Fin (K+1)) : (oldTree t i).written = t.dispatch i := by
  simp [Tree.written, oldTree, requestTree, fourReplyTree, Tree.render, old_written, Table.dispatch, Table.residual, payloadCase]

theorem written_new (t : Table K m) (i : Fin (count K)) : (newTree t i).written = t.splitBlock (residualState i) := by
  simp [Tree.written, newTree, requestTree, fourReplyTree, Tree.render, new_written, Table.splitBlock]

noncomputable def rowArrow {A : Ty Empty} (t : Tree L m A) : Obj A ⟶ Obj Y ⨿ Obj P :=
  ofRegion (t.free_typed (Γ := [])) ≫ (sumIso Y P).hom

noncomputable def emit {A D : Ty Empty} {a : Tm Instr} (h : Tm.BranchValue [A] a D) : Obj A ⟶ Obj D :=
  ofRegion (r := .br 0 a) (.br rfl h)

noncomputable def choose {A : Ty Empty} (b : Bool) : Obj A ⟶ Obj Bit := emit (literal_value b)

noncomputable def dropUnit {A : Ty Empty} : Obj A ⟶ Obj U := emit (.unit : Tm.BranchValue [A] (.unit : Tm Instr) U)

theorem compose_eq {A B D : Ty Empty} {r s v : Region Instr}
    (hr : ValueBranches [A] r [B]) (hs : ValueBranches [B] s [D]) (hv : ValueBranches [A] v [D])
    (h : r.lsubst (fun _ => s.renameVars (lift Nat.succ)) = v) :
    ofRegion hr ≫ ofRegion hs = ofRegion hv :=
  (ofRegion_comp hr hs (seqValueBranches hr hs)).trans ((ofRegion_eq_iff _ _).2 (by unfold compLSubst liftLSubstVars; rw [h]; exact Paper.Eqv.refl hv.hasType))

private theorem const_comp {A B D : Ty Empty} {a b : Tm Instr}
    (ha : Tm.BranchValue [A] a B) (hb : Tm.BranchValue [B] b D)
    (comm : (b.rename (lift Nat.succ)).subst (Tm.singleSubst a) = b)
    (h : Tm.BranchValue [A] b D) :
    emit ha ≫ emit hb = emit h := by
  unfold emit
  apply compose_eq _ _ _
  exact congrArg (Region.br 0) comm

theorem dropUnit_idem : dropUnit (A := U) ≫ dropUnit = dropUnit :=
  const_comp .unit .unit rfl .unit

theorem choose_eq {A : Ty Empty} (b : Bool) : choose (A := A) b = dropUnit ≫ injectBit b := by
  cases b
  · exact branch_inl_arrow (B := U) (.unit : Tm.BranchValue [A] (.unit : Tm Instr) U)
  · exact branch_inr_arrow (A := U) (.unit : Tm.BranchValue [A] (.unit : Tm Instr) U)

theorem emit_tag {i : Nat} {A D : Ty Empty} {a : Tm Instr} (h : At L i D)
    (ha : Tm.BranchValue [A] a D) :
    emit (tag_value h ha) = emit ha ≫ ofRegion (tagAt_typed h) := by
  symm
  unfold emit
  apply compose_eq _ _ _
  simp only [Region.lsubst, Region.renameVars, tag_arg_rename, Tm.rename, Region.substVars, tag_arg_subst, Tm.subst]
  rfl

theorem test_arrow (l r : Tree L m U) :
    rowArrow (.test l r) = sumDesc (rowArrow l) (rowArrow r) := by
  have hl := l.free_typed (Γ := [])
  have hr := r.free_typed (Γ := [])
  have shape : (.test l r : Tree L m Bit).free = Region.case (.var 0) (l.free.renameVars (lift Nat.succ)) (r.free.renameVars (lift Nat.succ)) := by
    change Region.case (.var 0) _ _ =
      Region.case (.var 0) (l.free.renameVars (lift Nat.succ)) (r.free.renameVars (lift Nat.succ))
    unfold Tree.free
    rw [free_rename _ _ _ rfl, free_rename _ _ _ rfl]
    rw [render_constant l 1, render_constant r 1]
  have hEq : ofRegion ((Tree.test l r).free_typed (Γ := [])) = ofRegion (caseValueBranches hl hr) :=
    (ofRegion_eq_iff _ _).2 (by unfold Tree.free at shape; rw [shape]; exact Paper.Eqv.refl (caseValueBranches hl hr).hasType)
  unfold rowArrow sumDesc
  rw [hEq, ← coprod_desc_ofRegion hl hr]
  simp only [Category.assoc, coprod.desc_comp]

private def askVar (op : Bool) (l r : Tree L m Bit) : Region Instr :=
  .case (.op (.ask op) (.var 0)) l.free r.free

private theorem askVar_typed (op : Bool) (l r : Tree L m Bit) :
    ValueBranches [Bit] (askVar op l r) [Silmaril.coprod Y P] :=
  .case (.op (.var (i := 0) rfl)) l.free_typed r.free_typed

private theorem askVar_eq (op : Bool) (l r : Tree L m Bit) :
    requestBranches op l.free r.free = askVar op l r := by
  change Region.case _ (((l.free.renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)))
    (((r.free.renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0))) = _
  unfold Tree.free
  rw [free_rename l 0 _ rfl, free_rename l 0 _ rfl, free_rename r 0 _ rfl, free_rename r 0 _ rfl,
    free_subst l 0 (Tm.singleSubst (.var 0)) rfl, free_subst r 0 (Tm.singleSubst (.var 0)) rfl]
  rfl

private theorem ask_prefix {A : Ty Empty} (op q : Bool) (l r : Tree L m Bit) :
    ofRegion ((Tree.ask (A := A) op q l r).free_typed (Γ := [])) =
      choose (A := A) q ≫ ofRegion (askVar_typed op l r) := by
  unfold choose emit
  symm
  apply compose_eq _ _ _
  have rename : (askVar op l r).renameVars (lift Nat.succ) = askVar op l r := by
    simp only [askVar, Tree.free, Region.renameVars, Tm.rename,
      free_rename l 0 (lift (lift Nat.succ)) rfl, free_rename r 0 (lift (lift Nat.succ)) rfl]
    rfl
  rw [Region.lsubst, rename]
  unfold askVar Tree.free
  simp only [Region.substVars, Tm.subst]
  rw [free_subst l 0 (Tm.liftSubst (Tm.singleSubst (literal q))) rfl,
    free_subst r 0 (Tm.liftSubst (Tm.singleSubst (literal q))) rfl]
  change Region.case _ _ _ = Region.case _ (l.render _ 1) (r.render _ 1)
  rw [render_constant l 1, render_constant r 1]
  rfl

theorem ask_arrow {A : Ty Empty} (op q : Bool) (l r : Tree L m Bit) :
    rowArrow (.ask (A := A) op q l r) =
      (choose q ≫ ofRegion (requestReply_typed op) ≫ (sumIso Bit Bit).hom) ≫
        coprod.desc (rowArrow l) (rowArrow r) := by
  unfold rowArrow
  rw [ask_prefix]
  have eq : ofRegion (askVar_typed op l r) =
      ofRegion (requestBranches_typed op l.free_typed r.free_typed) :=
    (ofRegion_eq_iff _ _).2 (askVar_eq op l r ▸ Paper.Eqv.refl (requestBranches_typed op l.free_typed r.free_typed).hasType)
  rw [eq, requestBranches_factor op (l.free_typed (Γ := [])) (r.free_typed (Γ := [])),
    ← coprod_desc_ofRegion (l.free_typed (Γ := [])) (r.free_typed (Γ := []))]
  simp only [Category.assoc, coprod.desc_comp]

theorem out_arrow {A : Ty Empty} (i : Fin m) (b : Bool) :
    rowArrow (.leaf (A := A) (Edge.out i b : Edge L m)) =
      choose b ≫ tag (fun _ : Fin m => Bit) i ≫ coprod.inl := by
  unfold rowArrow
  have hv := tag_value (SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i) (literal_value (Γ := [A]) b)
  have eq := branch_inl_arrow (A := Y) (B := P) hv
  change ofRegion ((Tree.leaf (A := A) (Edge.out i b : Edge L m)).free_typed (Γ := [])) =
    emit hv ≫ sumInl Y P at eq
  rw [eq, emit_tag (SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i) (literal_value (Γ := [A]) b)]
  simp only [sumInl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem next_arrow {A B : Ty Empty} {j : Nat} (h : At L j B) (a : Payload B) :
    rowArrow (.leaf (A := A) (Edge.next h a : Edge L m)) =
      emit (a.value (Γ := [A])) ≫ ofRegion (tagAt_typed h) ≫ coprod.inr := by
  unfold rowArrow
  have hv := tag_value h (a.value (Γ := [A]))
  have eq := branch_inr_arrow (A := Y) (B := P) hv
  change ofRegion ((Tree.leaf (A := A) (Edge.next h a : Edge L m)).free_typed (Γ := [])) =
    emit hv ≫ sumInr Y P at eq
  rw [eq, emit_tag h (a.value (Γ := [A]))]
  simp only [sumInr, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem edge_square {A : Ty Empty} (a : OrderedExits.Leaf K m × Bool) :
    rowArrow (.leaf (A := A) (oldEdge a)) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) =
      rowArrow (.leaf (A := A) (newEdge a)) := by
  rcases a with ⟨a,b⟩
  cases a with
  | exit i =>
    simp only [oldEdge, newEdge, out_arrow, Category.assoc, coprod.inl_map, Category.id_comp]
  | jump j =>
    change rowArrow (.leaf (Edge.next _ (.bit b))) ≫ _ = rowArrow (.leaf (Edge.next _ .unit))
    rw [next_arrow, next_arrow]
    change (choose b ≫ bitTag j ≫ coprod.inr) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) =
      dropUnit ≫ unitTag (j,b) ≫ coprod.inr
    rw [choose_eq]
    simp only [Category.assoc, coprod.inr_map]
    rw [← Category.assoc (bitTag j), ← Category.assoc (injectBit b), constructor_regroup (j,b)]

theorem request_square {A : Ty Empty} (t : Table K m) (s : State K) :
    rowArrow (requestTree (A := A) t oldEdge s) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) =
      rowArrow (requestTree (A := A) t newEdge s) := by
  unfold requestTree fourReplyTree
  simp only [ask_arrow, test_arrow, sumDesc, Category.assoc, coprod.desc_comp, edge_square]

def rowFin (R : Fin n → Ty Empty) {i A} (hi : At (List.ofFn R) i A) : Fin n :=
  ⟨i, by simpa only [List.length_ofFn] using (List.getElem?_eq_some_iff.1 hi).1⟩

theorem rowTy (R : Fin n → Ty Empty) {i A} (hi : At (List.ofFn R) i A) : R (rowFin R hi) = A :=
  Option.some.inj ((SSA.FiniteSum.at_ofFn R (rowFin R hi)).symm.trans hi)

def freeRows (R : Fin n → Ty Empty) (rows : ∀ i, Tree (List.ofFn R) m (R i)) :
    FreeRows (List.ofFn R) (Silmaril.coprod Y (packedExitType (List.ofFn R))) :=
  fun _ _ hi => ⟨(rows (rowFin R hi)).free, by
    have h : ValueBranches [R (rowFin R hi)] (rows (rowFin R hi)).free
        [Silmaril.coprod Y (packedExitType (List.ofFn R))] := (rows (rowFin R hi)).free_typed
    exact Eq.mp (congrArg (fun a => ValueBranches [a] (rows (rowFin R hi)).free
      [Silmaril.coprod Y (packedExitType (List.ofFn R))]) (rowTy R hi)) h⟩

theorem free_at (R : Fin n → Ty Empty) (rows : ∀ i, Tree (List.ofFn R) m (R i)) (i : Fin n) :
    tag R i ≫ freeDisp _ (freeRows R rows) = rowArrow (rows i) :=
  freeDisp_tag _ _ (SSA.FiniteSum.at_ofFn R i)

noncomputable def oldStep (t : Table K m) : Obj (Old K) ⟶ Obj Y ⨿ Obj (Old K) :=
  freeDisp _ (freeRows (fun _ => Bit) (oldTree t))

noncomputable def unitsStep (rows : Fin n → Tree (Units n) m U) :
    Obj (packedExitType (Units n)) ⟶ Obj Y ⨿ Obj (packedExitType (Units n)) :=
  freeDisp _ (freeRows (fun _ => U) rows)

noncomputable abbrev newStep (t : Table K m) := unitsStep (newTree t)

theorem newStep_at (t : Table K m) (s : State K) :
    unitTag s ≫ newStep t = rowArrow (requestTree (A := U) t newEdge s) := by
  change tag (fun _ : Fin (count K) => U) (residualIndex s) ≫
    freeDisp _ (freeRows (fun _ => U) (newTree t)) = _
  rw [free_at, newTree, residualState_index]

theorem dispatcher_square (t : Table K m) :
    oldStep t ≫ coprod.map (𝟙 (Obj Y)) (regroup K) = regroup K ≫ newStep t := by
  apply tag_ext (fun _ : Fin (K+1) => Bit)
  intro i
  apply bit_ext
  intro b
  have left : bitTag i ≫ oldStep t = rowArrow (oldTree t i) := free_at _ _ _
  have select : injectBit b ≫ rowArrow (oldTree t i) = rowArrow (requestTree t oldEdge (i,b)) := by
    rw [oldTree, test_arrow]
    cases b
    · exact sumInl_sumDesc _ _
    · exact sumInr_sumDesc _ _
  have reach := congrArg (· ≫ newStep t) (constructor_regroup (i,b))
  calc
    _ = (injectBit b ≫ rowArrow (oldTree t i)) ≫ coprod.map (𝟙 (Obj Y)) (regroup K) := by
      rw [← Category.assoc (bitTag i), left, Category.assoc]
    _ = rowArrow (requestTree (A := U) t newEdge (i,b)) := by rw [select, request_square]
    _ = unitTag (i,b) ≫ newStep t := (newStep_at t (i,b)).symm
    _ = _ := by simpa only [Category.assoc] using reach.symm

theorem ask_ignores_unit (op q : Bool) (l r : Tree L m Bit) :
    dropUnit ≫ rowArrow (.ask (A := U) op q l r) = rowArrow (.ask (A := U) op q l r) := by
  rw [ask_arrow]
  have h : dropUnit ≫ choose q = choose (A := U) q :=
    const_comp .unit (literal_value _) (by rw [literal_rename, literal_subst]) (literal_value _)
  simp only [Category.assoc, ← Category.assoc dropUnit (choose _), h]

theorem request_ignores_unit (op q : Bool) (arm : Bool → Bool → Edge L m) :
    dropUnit ≫ rowArrow (fourReplyTree (A := U) op q arm) =
      rowArrow (fourReplyTree (A := U) op q arm) :=
  ask_ignores_unit _ _ _ _

theorem newStep_ignores_unit (t : Table K m) (s : State K) :
    dropUnit ≫ unitTag s ≫ newStep t = unitTag s ≫ newStep t := by
  rw [newStep_at]
  exact request_ignores_unit _ _ _

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay
