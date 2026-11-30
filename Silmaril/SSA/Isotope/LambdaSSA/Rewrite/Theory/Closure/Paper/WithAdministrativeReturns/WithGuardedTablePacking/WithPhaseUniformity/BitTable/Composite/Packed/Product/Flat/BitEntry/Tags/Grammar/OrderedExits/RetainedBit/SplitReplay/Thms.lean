module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Readback

/-! # Native replay to the separately numbered Unit rows

Positional regrouping splits each local Bit summand into two actual
Unit tags. Both maps preserve the Unit bound by the constructor. The
literal split entry supplies `.unit`, which has the same entered loop
because each residual row ignores its Unit argument. This comparison
uses one guarded unfolding and requires no Unit η equation.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType ofRegion iterate)
open OrderedExits (Bits ResultTy)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
local notation "A" => packedExitType (Bits (K+1))
local notation "U" => packedExitType (Units (count K))
local notation "Y" => ResultTy m

/-- The exact state isomorphism consists of constructor injections and
copairing. The forward direction preserves the payload of each Bit tag. -/
noncomputable def packedStateIso (K : Nat) :
    Obj (packedExitType (Bits (K+1))) ≅ Obj (packedExitType (Units (count K))) :=
  SplitReplay.iso K

/-- Capture-free dispatchers read back from the written guarded rows. -/
noncomputable def Table.packedStep (t : Table K m) : Obj A ⟶ Obj Y ⨿ Obj A :=
  SplitReplay.oldStep t

noncomputable def Table.packedSplitStep (t : Table K m) : Obj U ⟶ Obj Y ⨿ Obj U :=
  SplitReplay.newStep t

/-- In default Paper the packed-state map preserves the exact outward
sum and commutes with the two dispatchers. -/
theorem Table.split_dispatch_square (t : Table K m) :
    t.packedStep ≫ coprod.map (𝟙 (Obj Y)) (packedStateIso K).hom =
      (packedStateIso K).hom ≫ t.packedSplitStep :=
  SplitReplay.dispatcher_square t

/-- Native replay from the original typed region to its separately
numbered residual CFG, at the original outward labels. -/
theorem Table.split_replay (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.split i) (Bits m) :=
  (t.specialize_replay i).trans (SplitReplay.split_replay_proof t i)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
