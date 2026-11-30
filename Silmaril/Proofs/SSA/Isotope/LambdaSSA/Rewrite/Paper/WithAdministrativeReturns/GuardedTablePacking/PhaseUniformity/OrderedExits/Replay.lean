module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Readback
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.TagMaps
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms

/-! # Native replay of ordered-exit row maps -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open CategoryTheory CategoryTheory.Limits
open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.TypeCategory
  (ofType ofRegion iterate sumIso sumInl sumInr coprod_desc_ofRegion)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (packedReadbackRep)
open CfgEta.TypeCategory (caseValueBranches)

variable {K L m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := signature.Instr)
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := signature.Instr) false
local notation "Out" => ResultTy m

theorem packed_shape_proof (t : Table K m) :
    t.source.packExits = .cfg t.entry (K+1) t.packedBlocks := by
  rw [Table.source, packExits_cfg, tag_entry_proof]
  congr 1
  exact funext (tag_row_proof t)

private theorem leaf_norm (b : Leaf K m) :
    (( (freeLeaf b).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)) =
      freeLeaf b := by
  cases b with
  | exit i =>
    change Region.br 0 (.inl ((((packedExitArg i.val (.var 0) : Tm signature.Instr).rename (lift Nat.succ)).rename
      (lift Nat.succ)).subst (Tm.singleSubst (.var 0)))) = _
    rw [packedExitArg_rename_var0 i.val (lift Nat.succ) rfl,
      packedExitArg_rename_var0 i.val (lift Nat.succ) rfl, packedExitArg_subst_var0 i.val (Tm.singleSubst (.var 0)) rfl]
    rfl
  | jump j =>
    change Region.br 0 (.inr ((((packedExitArg j.val (.var 0) : Tm signature.Instr).rename (lift Nat.succ)).rename
      (lift Nat.succ)).subst (Tm.singleSubst (.var 0)))) = _
    rw [packedExitArg_rename_var0 j.val (lift Nat.succ) rfl,
      packedExitArg_rename_var0 j.val (lift Nat.succ) rfl, packedExitArg_subst_var0 j.val (Tm.singleSubst (.var 0)) rfl]
    rfl

private noncomputable def leafArrow (b : Leaf K m) : Obj Bit ⟶ Obj Out ⨿ Obj (BitTags K) :=
  ofRegion (free_leaf_typed b (Γ := [])) ≫ (sumIso Out (BitTags K)).hom

private theorem arrow_exit (i : Fin m) :
    leafArrow (Leaf.exit i : Leaf K m) =
      ofRegion (tagAt_typed (SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i)) ≫ coprod.inl := by
  unfold leafArrow
  have h := branch_inl_arrow (A := Out) (B := BitTags K) (exit_value i (Γ := []))
  change ofRegion (free_leaf_typed (Leaf.exit i : Leaf K m) (Γ := [])) = _ at h
  rw [h]
  simp only [sumInl, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem arrow_jump (i : Fin (K+1)) :
    leafArrow (Leaf.jump i : Leaf K m) = tag i ≫ coprod.inr := by
  unfold leafArrow
  have h := branch_inr_arrow (A := Out) (B := BitTags K) (bitTag_value i (Γ := []))
  change ofRegion (free_leaf_typed (Leaf.jump i : Leaf K m) (Γ := [])) = _ at h
  rw [h]
  simp only [sumInr, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private noncomputable def ask (l : Bool) : Obj Bit ⟶ Obj Bit ⨿ Obj Bit :=
  ofRegion (requestReply_typed l) ≫ (sumIso Bit Bit).hom

private theorem step_at (t : Table K m) (i : Fin (K+1)) :
    tag i ≫ step t = ask (t.label i) ≫ coprod.desc (leafArrow (t.branch i false)) (leafArrow (t.branch i true)) := by
  let hL := free_leaf_typed (t.branch i false) (Γ := [])
  let hR := free_leaf_typed (t.branch i true) (Γ := [])
  have written : requestBranches (t.label i) (freeLeaf (t.branch i false)) (freeLeaf (t.branch i true)) = free t i := by
    change Region.case _
      ((((freeLeaf _).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)))
      ((((freeLeaf _).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0))) = _
    rw [leaf_norm (t.branch i false), leaf_norm (t.branch i true)]
    rfl
  have eq : ofRegion (free_typed t i) = ofRegion (requestBranches_typed (t.label i) hL hR) := by
    apply (Paper.TypeCategory.ofRegion_eq_iff _ _).2
    exact written ▸ Paper.Eqv.refl (requestBranches_typed (t.label i) hL hR).hasType
  change tag i ≫ freeDisp _ (freeOfBlocks (free t) (free_typed t)) = _
  rw [freeDisp_tag _ _ (atBit i)]
  change ofRegion (free_typed t i) ≫ (sumIso Out (BitTags K)).hom = _
  rw [eq, requestBranches_factor (t.label i) hL hR, ← coprod_desc_ofRegion hL hR]
  simp [ask, leafArrow, Category.assoc, coprod.desc_comp]

private theorem leaf_map (f : Fin (K+1) → Fin (L+1)) (b : Leaf K m) :
    leafArrow b ≫ coprod.map (𝟙 _) (tagMap f) = leafArrow (b.map f) := by
  cases b with
  | exit i =>
    change leafArrow (Leaf.exit i : Leaf K m) ≫ _ = leafArrow (Leaf.exit i : Leaf L m)
    rw [arrow_exit, arrow_exit, Category.assoc, coprod.inl_map, Category.id_comp]
  | jump j =>
    change leafArrow (Leaf.jump j : Leaf K m) ≫ _ = leafArrow (Leaf.jump (f j) : Leaf L m)
    rw [arrow_jump, arrow_jump, Category.assoc, coprod.inr_map, ← Category.assoc, tag_map_at]

private theorem step_square {s : Table K m} {t : Table L m} {f} (h : RowMap s t f) :
    step s ≫ coprod.map (𝟙 _) (tagMap f) = tagMap f ≫ step t := by
  apply bit_ext
  intro i
  rw [← Category.assoc, ← Category.assoc, tag_map_at, step_at, step_at, h.opcode]
  simp only [Category.assoc, coprod.desc_comp, leaf_map, h.branch]

private theorem readback_congr {e e' : Region signature.Instr} {rows rows' : Fin (K+1) → Region signature.Instr}
    (he : ValueBranches [Bit] e (Bits (K+1) ++ [Out]))
    (he' : ValueBranches [Bit] e' (Bits (K+1) ++ [Out]))
    (hr : ∀ i, ValueBranches [Bit, Bit] (rows i) (Bits (K+1) ++ [Out]))
    (hr' : ∀ i, ValueBranches [Bit, Bit] (rows' i) (Bits (K+1) ++ [Out]))
    (h : e = e') (g : rows = rows') :
    (packedReadbackRep (fun _ : Fin (K+1) => Bit) he hr).val =
      (packedReadbackRep (fun _ : Fin (K+1) => Bit) he' hr').val := by
  subst e'
  subst rows'
  rfl

private noncomputable def packedRep (t : Table K m) :=
  packedReadbackRep (fun _ : Fin (K+1) => Bit) (t.entry_typed (D := [Out])) t.packedBlocks_typed

private theorem source_to_readback (t : Table K m) :
    WithPhaseUniformity.Eqv false [Bit] t.source
      ((packedRep t).val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) := by
  have replay := WithGuardedTablePacking.retraction false (fun _ : Fin (K+1) => Bit)
    (t.entry_typed (D := Bits m)) t.blocks_typed
  let regs : Fin (K+1) → Ty Empty := fun _ => Bit
  have shape := readback_congr (m := m)
    (tagExits_entry regs (t.entry_typed (D := Bits m))) (t.entry_typed (D := [Out]))
    (tagExits_row regs t.blocks_typed) t.packedBlocks_typed
    (tag_entry_proof t) (funext (tag_row_proof t))
  exact WithPhaseUniformity.ofTablePacking false (shape ▸ replay)

theorem map_replay_proof {s : Table K m} {t : Table L m} {f} (sim : RowMap s t f) :
    WithPhaseUniformity.Eqv false [Bit] s.source t.source (Bits m) := by
  have loop := tag_uniform_any f (step s) (step t) (step_square sim)
  have entered : (Proj).map (tag s.start ≫ iterate (step s)) =
      (Proj).map (tag t.start ≫ iterate (step t)) := by
    rw [(Proj).map_comp, loop, ← (Proj).map_comp, ← Category.assoc, tag_map_at, sim.start]
  have eq : (Proj).map (ofRegion (packedRep s).property) = (Proj).map (ofRegion (packedRep t).property) := by
    unfold packedRep
    rw [readback_proof, readback_proof]
    exact entered
  have packed := (Paper.Extension.Singleton.ofRegion_eq_iff (WithPhaseUniformity.Step false)
    (packedRep s).property (packedRep t).property).1 eq
  have decoded := packed.lsubstPost (packedRep s).property (packedRep t).property
    (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType)
  exact (source_to_readback s).trans (decoded.trans (source_to_readback t).symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
