module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.RequestTrees.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K M m : Nat}

private theorem tag_lift (n : Nat) :
    liftLSubstVars (tagExits (Φ := signature.Instr) n) = tagExits n := by
  funext i
  rw [liftLSubstVars]
  by_cases hi : i < n
  · rw [tagExits_local hi]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [tagExits_outward]
    change Region.br n ((packedExitArg j (.var 0)).rename (lift Nat.succ)) = _
    rw [packedExitArg_rename_var0 j (lift Nat.succ) rfl]

private theorem pack_tree (t : Tree K (.ordered m)) :
    t.block.lsubst (tagExits (K+1)) = t.packed := by
  induction t with
  | leaf b =>
    cases b with
    | jump i =>
      change (tagExits (Φ := signature.Instr) (K+1) i.val).substVars (Tm.singleSubst (.var 0)) = _
      rw [tagExits_local i.isLt]
      rfl
    | exit i =>
      change (tagExits (Φ := signature.Instr) (K+1) (K+1+i.val)).substVars (Tm.singleSubst (.var 0)) = _
      rw [tagExits_outward]
      change Region.br (K+1) ((packedExitArg i.val (.var 0)).subst (Tm.singleSubst (.var 0))) = _
      rw [packedExitArg_subst_var0 i.val (Tm.singleSubst (.var 0)) rfl]
      rfl
  | ask l a b ha hb =>
    change Region.case _ (a.block.lsubst (liftLSubstVars (tagExits (K+1))))
      (b.block.lsubst (liftLSubstVars (tagExits (K+1)))) = _
    rw [tag_lift, ha, hb]
    rfl

theorem pack_shape (t : Table K (.ordered m)) : t.source.packExits = t.packed := by
  have he : t.entry.lsubst (tagExits (K+1)) = t.entry := by
    rw [Table.entry, Region.lsubst, tagExits_local t.start.isLt]
    rfl
  rw [Table.source, packExits_cfg, he, Table.packed]
  congr 1
  funext i
  simp only [Table.blocks, Table.packedBlocks, tag_lift, pack_tree]

private theorem decoded (t : Table K (.ordered m)) :
    WithGuardedTablePacking.Eqv false [Bit]
      (t.packed.lsubst (fun _ => unpackExits (OrderedExits.Bits m))) t.source (OrderedExits.Bits m) :=
  pack_shape t ▸ .paper (.cfgEta (.native t.source_typed.unpack_packExits))

theorem decode_replay {t : Table K (.ordered m)} {u : Table M (.ordered m)}
    (h : WithGuardedTablePacking.Eqv false [Bit] t.packed u.packed [OrderedExits.ResultTy m]) :
    WithGuardedTablePacking.Eqv false [Bit] t.source u.source (OrderedExits.Bits m) :=
  (decoded t).symm.trans ((h.lsubstPost
    t.packed_typed u.packed_typed
    (fun _ _ hi => ((unpackExits_valueFamily [Bit] (OrderedExits.Bits m)) hi).hasType)).trans (decoded u))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
