module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Nested.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Specialization
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Dispatch

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open OrderedExits (Bits)
open SplitReplay (U Edge Tree oldEdge fourReplyTree)
open Paper.WithCaseBind.BitQuery (constructorBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}
local notation "E" => WithGuardedTablePacking.Eqv false
local notation "L" => Bits (K+1) ++ Bits m

@[expose] def replyTree (t : Table K m) (s : State K) (tag : Bool) : SplitReplay.Tree (Bits (K+1)) m Bit :=
  match t.second s.1 tag with
  | none => .test (.leaf (oldEdge (t.immediate s.1 s.2 tag false))) (.leaf (oldEdge (t.immediate s.1 s.2 tag true)))
  | some op => SplitReplay.oldTree (t.secondBody s.1 s.2 tag op) s.1

@[expose] def requestTree (t : Table K m) (s : State K) : SplitReplay.Tree (Bits (K+1)) m U :=
  .ask (t.label s.1) (t.query s.1 s.2) (replyTree t s false) (replyTree t s true)

@[expose] def bitTree (t : Table K m) (i : Fin (K+1)) : SplitReplay.Tree (Bits (K+1)) m Bit :=
  .test (requestTree t (i,false)) (requestTree t (i,true))

private theorem transfer_written (a : OrderedExits.Leaf K m × Bool) :
    (oldEdge a).written = transfer a := by
  rcases a with ⟨l,b⟩
  cases l <;> simp [oldEdge, Edge.written, transfer, OrderedExits.Leaf.index, SplitReplay.Payload.term, Bits]

private theorem reply_written (t : Table K m) (s : State K) (tag : Bool) :
    (replyTree t s tag).written =
      match t.second s.1 tag with
      | none => payloadCase 0 (t.immediate s.1 s.2 tag)
      | some op => (t.secondBody s.1 s.2 tag op).dispatch s.1 := by
  unfold replyTree
  split
  · simp [SplitReplay.Tree.written, SplitReplay.Tree.render, payloadCase, transfer_written]
  · exact SplitReplay.written_old _ _

private theorem specialize_reply (t : Table K m) (s : State K) (tag : Bool) {Γ : VCtx (Ty Empty)} :
    E (Bit :: Γ) (t.arm s.1 s.2 tag) (replyTree t s tag).written L := by
  cases h : t.second s.1 tag <;> simp only [reply_written, Table.arm, h]
  · exact .refl (payloadCase_typed (index := 0) rfl _).hasType
  · exact block_in_context _ _

private theorem arm_subst (t : Table K m) (i : Fin (K+1)) (q tag : Bool)
    (θ η : Nat → Tm Instr) (keep : θ 0 = η 0) :
    (t.arm i q tag).substVars θ = (t.arm i q tag).substVars η := by
  have under (a : OrderedExits.Leaf K m × Bool) (σ : Nat → Tm Instr) :
      (transfer a).substVars σ = transfer a :=
    congrArg (Region.br a.1.index) (SplitReplay.literal_subst _ _)
  unfold Table.arm
  split
  · simp [payloadCase, Region.substVars, Tm.subst, keep, under]
  · simp [RetainedBit.Table.block, RetainedBit.Table.arm, payloadCase, queryTerm, Region.substVars, Tm.subst,
      SplitReplay.literal_subst, under, Tm.liftSubst, Tm.rename, keep]

private theorem arm_at (t : Table K m) (i : Fin (K+1)) (q tag : Bool) :
    E [Bit,U,Bit,Bit]
      ((.case (.var 1) ((t.arm i false tag).renameVars Nat.succ) ((t.arm i true tag).renameVars Nat.succ) :
        Region Instr).substVars (Tm.liftSubst (remember q)))
      (replyTree t (i,q) tag).written L := by
  have keep (p : Bool) :
      (((t.arm i p tag).renameVars Nat.succ).substVars (Tm.liftSubst (Tm.liftSubst (remember q)))) =
        (t.arm i p tag).renameVars Nat.succ := by
    rw [substVars_renameVars, ← substVars_var ((t.arm i p tag).renameVars Nat.succ), substVars_renameVars]
    exact arm_subst t i p tag _ _ rfl
  simp only [Region.substVars, Tm.subst, keep]
  rw [show Tm.liftSubst (remember q) 1 = constructorBit q (.var 1) by cases q <;> rfl]
  let h (b : Bool) : ValueBranches [U,Bit,U,Bit,Bit] ((t.arm i b tag).renameVars Nat.succ) L := (t.arm_typed i b tag (Γ := [U,Bit,Bit])).renameVars (SSA.Ren.wk [Bit,U,Bit,Bit] U)
  have reduce (b : Bool) :
      ((t.arm i b tag).renameVars Nat.succ).substVars (Tm.singleSubst (.var 1)) = t.arm i b tag := by
    rw [substVars_renameVars]
    exact (arm_subst t i b tag _ Tm.var rfl).trans (substVars_var _)
  refine (show E _ _ (t.arm i q tag) L from ?_).trans (specialize_reply t (i,q) tag)
  cases q
  · refine .paper (.cfgEta (.native (.trans (.base (.caseInl (.var (i := 1) rfl) (h false).hasType (h true).hasType)) ?_)))
    simpa only [reduce] using SubstitutionEquiv.letValue (.var (i := 1) rfl) (h false).hasType
  · refine .paper (.cfgEta (.native (.trans (.base (.caseInr (.var (i := 1) rfl) (h false).hasType (h true).hasType)) ?_)))
    simpa only [reduce] using SubstitutionEquiv.letValue (.var (i := 1) rfl) (h true).hasType

private theorem leaf_typed (a : Edge (Bits (K+1)) m) {Γ : VCtx (Ty Empty)} :
    ValueBranches Γ a.written L := by
  cases a with
  | out e b =>
    change ValueBranches _ (.br ((Bits (K+1)).length+e.val) (literal b)) _
    simpa only [transfer, OrderedExits.Leaf.index, List.length_ofFn] using
      (transfer_typed (Γ := Γ) ((.exit e,b) : OrderedExits.Leaf K m × Bool))
  | next atPos payload =>
    exact .br (List.getElem?_append_left (List.getElem?_eq_some_iff.1 atPos).1 |>.trans atPos) payload.value

private theorem tree_typed {A : Ty Empty} (t : SplitReplay.Tree (Bits (K+1)) m A) {Γ : VCtx (Ty Empty)} :
    ValueBranches (A :: Γ) t.written L := by
  unfold SplitReplay.Tree.written
  induction t generalizing Γ with
  | leaf a => exact leaf_typed a
  | test l r hl hr =>
    exact .case (.var (i := 0) rfl) (by simpa only [SplitReplay.render_constant] using hl) (by simpa only [SplitReplay.render_constant] using hr)
  | ask op q l r hl hr =>
    exact .case (.op (literal_value q).hasType) (by simpa only [SplitReplay.render_constant] using hl) (by simpa only [SplitReplay.render_constant] using hr)

private theorem block_at (t : Table K m) (i : Fin (K+1)) (b : Bool) :
    E [U,Bit,Bit] ((t.block i).substVars (remember b)) (requestTree t (i,b)).written L := by
  change E _ _ (.case (.op (.ask (t.label i)) (literal (t.query i b))) _ _) _
  rw [show (replyTree t (i,b) false).render (fun _ => Edge.written) 1 = _ from SplitReplay.render_constant _ _,
    show (replyTree t (i,b) true).render (fun _ => Edge.written) 1 = _ from SplitReplay.render_constant _ _]
  have ha := (query_at (t.query i) b (Γ := [Bit,Bit])).typed.1
  refine (Paper.Extension.Eqv.case (.op ha) (arm_at t i b false) (arm_at t i b true)).trans ?_
  exact ofAdministrativeReturns false (WithAdministrativeReturns.ofConstructorOperands false
    (WithConstructorCaseOperands.Step.caseCall (.ask (t.label i)) (query_at (t.query i) b) rfl
      (tree_typed (replyTree t (i,b) false)) (tree_typed (replyTree t (i,b) true))).replay)

theorem bit_tree_row (t : Table K m) (i : Fin (K+1)) :
    E [Bit,Bit] (t.block i) (bitTree t i).written L :=
  (newest_eta (t.block_typed i).hasType).trans (by
    change E _ _ (.case (.var 0) _ _) _
    rw [show (requestTree t (i,false)).render (fun _ => Edge.written) 1 = _ from SplitReplay.render_constant _ _,
      show (requestTree t (i,true)).render (fun _ => Edge.written) 1 = _ from SplitReplay.render_constant _ _]
    exact .case (.var (i := 0) rfl) (block_at t i false) (block_at t i true))

theorem bit_tree_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit,Bit] (bitTree t i).written L :=
  tree_typed (bitTree t i)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
