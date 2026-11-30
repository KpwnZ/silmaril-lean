module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open CategoryTheory CategoryTheory.Limits
open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.LambdaSSA.Region.CfgEta.TypeCategory
  (seqValueBranches whiskerLeftRegion whiskerLeftRegion_typed)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.TypeCategory (ofType ofRegion sumIso iterate)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (carryExit orderedRow entry_route packedReadbackRep)

variable {K m : Nat}
local notation "Ip" => signature.Instr
local notation "Out" => ResultTy m

private theorem lift_tag_local (i : Fin (K+1)) :
    liftLSubstVars (tagExits (Φ := Ip) (K+1)) i.val = .br i.val (.var 0) := by
  unfold liftLSubstVars
  rw [tagExits_local i.isLt]
  rfl

private theorem tag_leaf (b : Leaf K m) :
    (Region.br b.index (.var 0)).lsubst (liftLSubstVars (liftLSubstVars (tagExits (K+1)))) = b.packed := by
  cases b with
  | jump i =>
    change ((liftLSubstVars (liftLSubstVars (tagExits (Φ := Ip) (K+1))) i.val).substVars
      (Tm.singleSubst (.var 0))) = _
    rw [liftLSubstVars, lift_tag_local i]
    rfl
  | exit i =>
    change (((tagExits (Φ := Ip) (K+1) (K+1+i.val)).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)) = _
    rw [tagExits_outward]
    change Region.br (K+1) ((((packedExitArg i.val (.var 0) : Tm Ip).rename (lift Nat.succ)).rename
      (lift Nat.succ)).subst (Tm.singleSubst (.var 0))) = _
    rw [packedExitArg_rename_var0 i.val (lift Nat.succ) rfl,
      packedExitArg_rename_var0 i.val (lift Nat.succ) rfl,
      packedExitArg_subst_var0 i.val (Tm.singleSubst (.var 0)) rfl]
    rfl

theorem tag_entry_proof (t : Table K m) : t.entry.lsubst (tagExits (K+1)) = t.entry := by
  unfold Table.entry
  rw [Region.lsubst, tagExits_local t.start.isLt]
  rfl

theorem tag_row_proof (t : Table K m) (i : Fin (K+1)) :
    (t.blocks i).lsubst (liftLSubstVars (tagExits (K+1))) = t.packedBlocks i := by
  change Region.case _ ((Region.br _ _).lsubst _) ((Region.br _ _).lsubst _) = _
  rw [tag_leaf, tag_leaf]
  rfl

@[expose] def freeLeaf : Leaf K m → Region Ip
  | .exit i => .br 0 (.inl (packedExitArg i.val (.var 0)))
  | .jump j => .br 0 (.inr (packedExitArg j.val (.var 0)))

theorem free_leaf_typed (b : Leaf K m) {Γ : VCtx (Ty Empty)} :
    ValueBranches (Bit :: Γ) (freeLeaf b) [Silmaril.coprod Out (BitTags K)] := by
  cases b with
  | exit i => exact .br rfl (.inl (exit_value i))
  | jump j => exact .br rfl (.inr (bitTag_value j))

@[expose] def free (t : Table K m) (i : Fin (K+1)) : Region Ip :=
  .case (.op (.ask (t.label i)) (.var 0)) (freeLeaf (t.branch i false)) (freeLeaf (t.branch i true))

theorem free_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (free t i) [Silmaril.coprod Out (BitTags K)] :=
  .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
    (free_leaf_typed (t.branch i false)) (free_leaf_typed (t.branch i true))

/-- The same capture-free tagged loop computation as for the single-exit
grammar, with the original outward position kept in the return tag. -/
@[expose] noncomputable def step (t : Table K m) :
    ofType (Φ := Ip) (BitTags K) ⟶ ofType Out ⨿ ofType (BitTags K) :=
  freeDisp _ (freeOfBlocks (free t) (free_typed t))

private def wrapLeaf (r : Region Ip) : Region Ip :=
  ((r.renameVars (lift (lift (Nat.succ ∘ Nat.succ)))).lsubst
    (liftLSubstVars (fun _ => .br 0 (.pair (.var 2) (.var 0))))).lsubst
    (liftLSubstVars (liftLSubstVars (liftLSubstVars (fun _ => dropCase.renameVars (lift Nat.succ)))))

private def readLeaf (r : Region Ip) : Region Ip :=
  ((r.lsubst (liftLSubstVars (carryExit 1 (K+1))))).renameVars (lift (lift (lift Nat.succ)))

private theorem wrap_read (b : Leaf K m) :
    Paper.Eqv [Bit, Bit, Bit, Silmaril.product Bit Bit] (wrapLeaf (freeLeaf b)) (readLeaf (K := K) b.packed)
      [Silmaril.coprod Out (Silmaril.product Bit (BitTags K))] := by
  have rename0 (i : Nat) := packedExitArg_rename_var0 i (lift (lift (Nat.succ ∘ Nat.succ))) rfl
  have sub0 (i : Nat) := packedExitArg_subst_var0 i (Tm.singleSubst (.var 0)) rfl
  have tail0 (i : Nat) := packedExitArg_rename_var0 i (lift (lift (lift Nat.succ))) rfl
  cases b with
  | exit i =>
    have right : readLeaf (K := K) (Leaf.exit i : Leaf K m).packed = .br 0 (.inl (packedExitArg i.val (.var 0))) := by
      unfold readLeaf Leaf.packed
      rw [Region.lsubst, liftLSubstVars, carryExit_exit]
      change Region.br 0 (.inl ((packedExitArg i.val (.var 0)).rename (lift (lift (lift Nat.succ))))) = _
      rw [tail0]
    rw [right]
    have left :
        wrapLeaf (freeLeaf (Leaf.exit i : Leaf K m)) =
        .let₂ (.pair (.var 2) (.inl (packedExitArg i.val (.var 0))))
          (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0))))) :=
      congrArg (fun x => Region.let₂ (.pair (.var 2) (.inl x))
        (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0)))))) (rename0 i.val)
    rw [left]
    exact dropCase_return (X := Bit) (i := 2) rfl (exit_value i)
  | jump j =>
    have right : readLeaf (K := K) (Leaf.jump j : Leaf K m).packed =
        .br 0 (.inr (.pair (.var 2) (packedExitArg j.val (.var 0)))) := by
      unfold readLeaf Leaf.packed
      rw [Region.lsubst, liftLSubstVars, carryExit_block 1 j]
      change Region.br 0 (.inr (.pair (.var 2)
        ((((packedExitArg j.val (.var 0) : Tm Ip).rename (lift Nat.succ)).subst (Tm.singleSubst (.var 0))).rename
          (lift (lift (lift Nat.succ)))))) = _
      rw [packedExitArg_rename_var0 j.val (lift Nat.succ) rfl, sub0, tail0]
    rw [right]
    have left :
        wrapLeaf (freeLeaf (Leaf.jump j : Leaf K m)) =
        .let₂ (.pair (.var 2) (.inr (packedExitArg j.val (.var 0))))
          (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0))))) :=
      congrArg (fun x => Region.let₂ (.pair (.var 2) (.inr x))
        (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0)))))) (rename0 j.val)
    rw [left]
    exact dropCase_jump (X := Bit) (i := 2) rfl (bitTag_value j)

private theorem row_lift (t : Table K m) (i : Fin (K+1)) :
    Paper.Eqv [Silmaril.product Bit Bit] (seqRegion (whiskerLeftRegion (free t i)) dropCase)
      (Paper.RetainedLet.unpackBody ((t.packedBlocks i).lsubst (carryExit 1 (K+1))))
      [Silmaril.coprod Out (Silmaril.product Bit (BitTags K))] :=
  .let₂ (A := Bit) (B := Bit) (.var rfl)
    (.case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
      (wrap_read (t.branch i false)) (wrap_read (t.branch i true)))

private theorem cast_pair {A : Ty Empty} {r s : Region Ip} {L : LCtx (Ty Empty)}
    (h : A = Bit) (eq : Paper.Eqv [Silmaril.product Bit Bit] r s L) :
    Paper.Eqv [Silmaril.product Bit A] r s L := h.symm ▸ eq

private theorem row_cert (t : Table K m) (j : Fin (Bits (K+1)).length) :
    ofRegion (orderedRow (fun _ : Fin (K + 1) => Bit) t.packedBlocks_typed j).property =
      ofRegion (seqValueBranches
        (whiskerLeftRegion_typed Bit ((freeOfBlocks (free t) (free_typed t)) (atGet _ j)).property)
        (dropCase_typed (X := Bit) (B := Out) (A := BitTags K))) :=
  (Paper.TypeCategory.ofRegion_eq_iff _ _).2
    (cast_pair (eq_of_atBit (atGet _ j)) (row_lift t ⟨j.val, by simpa using j.isLt⟩).symm)

private theorem entry_cert (t : Table K m) :
    ofRegion (entry_route (fun _ : Fin (K+1) => Bit) (t.entry_typed (D := [Out]))) =
      ofRegion (r := .br 0 (.inr (.pair (.var 0) (packedExitArg t.start.val (.var 0)))))
        (.br (L := [Silmaril.coprod Out (Silmaril.product Bit (BitTags K))]) rfl
          (.inr (.pair (.var (i := 0) rfl) (bitTag_value t.start)))) := by
  apply (Paper.TypeCategory.ofRegion_eq_iff _ _).2
  have shape : t.entry.lsubst (carryExit 0 (K+1)) =
      .br 0 (.inr (.pair (.var 0) (packedExitArg t.start.val (.var 0)))) := by
    unfold Table.entry
    rw [Region.lsubst, carryExit_block 0 t.start]
    change Region.br 0 (.inr (.pair (.var 0)
      ((packedExitArg t.start.val (.var 0)).subst (Tm.singleSubst (.var 0))))) = _
    rw [packedExitArg_subst_var0 t.start.val (Tm.singleSubst (.var 0)) rfl]
  change Paper.Eqv [Bit] (t.entry.lsubst (carryExit 0 (K+1))) _ _
  rw [shape]
  have hv : ValueBranches [Bit] (.br 0 (.inr (.pair (.var 0) (packedExitArg t.start.val (.var 0)))))
      [Silmaril.coprod Out (Silmaril.product Bit (BitTags K))] :=
    .br rfl (.inr (.pair (.var (i := 0) rfl) (bitTag_value t.start)))
  exact .refl hv.hasType

theorem readback_proof (t : Table K m) :
    ofRegion (packedReadbackRep (fun _ : Fin (K+1) => Bit) (t.entry_typed (D := [Out])) t.packedBlocks_typed).property =
      ofRegion (bitTag_typed t.start) ≫ iterate (step t) :=
  packedReadback_erase _ t.entry_typed t.packedBlocks_typed _ (row_cert t) (bitTag_value t.start) (entry_cert t)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
