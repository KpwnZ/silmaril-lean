module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Nested.Outline
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open SplitReplay (U injectBit bitsReadback bit_ext literal_bits_entry old_entry_typed)
open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}
set_option backward.isDefEq.respectTransparency false

theorem outline_replay_proof (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.outlined i) (Bits m) := by
  let hb := bit_tree_typed t
  let left := bitsReadback i hb
  let right := graphReadback t.residual (rootEntry i)
  have arrow : ofRegion left.property = ofRegion right.property := by
    apply bit_ext
    intro q
    rw [show ofRegion left.property = _ from literal_bits_entry i (bitTree t) hb (fun _ => rfl)]
    rw [show injectBit q ≫ ofRegion right.property = _ from graph_entry t.residual (rootEntry i) q]
    exact entered_step t i q
  have eq := (ofRegion_eq_iff _ _).1 arrow
  have packLeft := WithGuardedTablePacking.retraction false (fun _ => Bit) (old_entry_typed (m := m) i) hb
  have packRight := WithGuardedTablePacking.retraction false (fun _ => U) (residualEntry_typed (m := m) (rootEntry i))
    t.residual.block_typed
  have lower : WithGuardedTablePacking.Eqv false [Bit]
      (left.val.lsubst (fun _ => unpackExits (Bits m)))
      (right.val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    .paper (.lsubstPost eq left.property right.property
      (fun _ _ hi => ((unpackExits_valueFamily [Bit] (Bits m)) hi).hasType))
  have specialize : WithGuardedTablePacking.Eqv false [Bit] (t.enter i)
      (.cfg (.br i.val (.var 0)) (K+1) (fun j => (bitTree t j).written)) (Bits m) :=
    .cfg (fun _ => Bit) (.refl (old_entry_typed (m := m) i).hasType) (bit_tree_row t)
  exact specialize.trans (packLeft.trans (lower.trans packRight.symm))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
