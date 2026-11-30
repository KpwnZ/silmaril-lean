module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Entry
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Blocks
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Replay
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits ResultTy)
open SplitReplay (U tag choose dropUnit injectBit bitsReadback bit_ext literal_bits_entry old_entry_typed rowArrow)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

set_option backward.isDefEq.respectTransparency false

variable {V S m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)

private theorem selected_loop (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool) :
    resultArrow (t.resolve (.jump i b)) ≫ coprod.desc (𝟙 (Obj (ResultTy m))) (iterate (groupedStep t.visible)) =
      rightLeg t.visible.residual (t.seed i b) := by
  cases h : t.resolve (.jump i b) with
  | exit e q =>
    change rowArrow (leafRow (.exit e q : Transfer V m)) ≫ _ = _
    simp only [Table.seed, h, rightLeg, leafRow, Transfer.action, SplitReplay.newEdge, SplitReplay.out_arrow,
      Category.assoc, coprod.inl_desc, Category.comp_id]
  | jump j q =>
    have tagRow : rowArrow (leafRow (.jump j q : Transfer V m)) =
        dropUnit ≫ SplitReplay.unitTag (j,q) ≫ coprod.inr :=
      SplitReplay.next_arrow (ClassMaps.atPos (X := U) (residualIndex (K := V) (j,q))) .unit
    change rowArrow (leafRow (.jump j q : Transfer V m)) ≫ _ = _
    simp only [Table.seed, h, rightLeg, tagRow, Category.assoc, coprod.inr_desc, rootEntry]
    rw [outlined_root t.visible]

theorem normalize_replay_proof (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.normalized i) (Bits m) := by
  let rows := fun j => programTree (t.program j)
  let hb := fun j => (rows j).written_typed (Γ := [Bit])
  let left := bitsReadback i hb
  let right := selectedReadback t.visible.residual (t.seed i)
  have arrow : ofRegion left.property = ofRegion right.property := by
    apply bit_ext
    intro q
    rw [show ofRegion left.property = _ from literal_bits_entry i rows hb (fun _ => rfl)]
    rw [show injectBit q ≫ ofRegion right.property = _ from literal_selected_entry t.visible.residual (t.seed i) q]
    exact (entered_bits t i q).trans (selected_loop t i q)
  have eq := (ofRegion_eq_iff _ _).1 arrow
  have packLeft := WithGuardedTablePacking.retraction false (fun _ => Bit) (old_entry_typed (m := m) i) hb
  have packRight := WithGuardedTablePacking.retraction false (fun _ => U)
    (selectedEntry_typed (t.seed i)) t.visible.residual.block_typed
  have lower : WithGuardedTablePacking.Eqv false [Bit]
      (left.val.lsubst (fun _ => unpackExits (Bits m)))
      (right.val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    .paper (.lsubstPost eq left.property right.property
      (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType))
  have specialize : WithGuardedTablePacking.Eqv false [Bit] (t.enter i)
      (.cfg (.br i.val (.var 0)) (lastHeader V S+1) (fun j => (rows j).written)) (Bits m) :=
    .cfg (fun _ => Bit) (.refl (old_entry_typed (m := m) i).hasType) (fun j => program_tree_row (t.program j))
  exact specialize.trans (packLeft.trans (lower.trans packRight.symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
