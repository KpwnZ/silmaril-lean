module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Regrouping.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DelimitedTree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Unrolling.Positional.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Regrouping.Witness

/-! # Unmarked round ambiguity with native replay

The visible primitive has the same label in every request. The literal
rows have different one-round arrows. The binary-fold law nevertheless
derives the loop equation at the two ordered outward positions.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Regrouping

open Silmaril.Elgot (iter)
open Paper.BoundSimulation (thenLocal)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

theorem one_typed : ValueBranches [Bit] one Exits :=
  .cfg registers entry_typed (fun _ => oneRow_typed_proof [Bit])

theorem two_typed : ValueBranches [Bit] two Exits :=
  .cfg registers entry_typed (fun _ => twoRow_typed_proof [Bit])

theorem literal_grouping : thenLocal oneRow oneRow = twoRow := rfl

theorem replay_binaryFold : Paper.WithCaseReturns.BinaryFold.Eqv false [Bit] two one Exits :=
  replay_fold_proof

theorem replay : WithAdministrativeReturns.Eqv false [Bit] two one Exits :=
  replay_binaryFold.mapSeed (fun h => .inl (.inl (.inl (.inl h))))

/-- Validity holds in the existing coherent shared-tensor, central-unit
strong Elgot Freyd class by soundness of binary-fold replay. -/
theorem valid : Valid two_typed.hasType one_typed.hasType :=
  valid_of_eqv false (ofAdministrativeReturns false replay) _ _

theorem same_complete_traces : observe two = observe one :=
  funext (observe_eq_of_valid valid)

theorem observe_one (g : Bool) : observe one g = iter oneTree.run g :=
  oneTree.observe_feedback g

theorem observe_two (g : Bool) : observe two g = iter twoTree.run g :=
  twoTree.observe_feedback g

/-- The first event in the one-round body already allows feedback.
The two-round body can take the same path only with a second request. -/
theorem different_steps :
    Silmaril.Elgot.ExceptT.body oneTree.run false ≠ Silmaril.Elgot.ExceptT.body twoTree.run false :=
  different_steps_proof

/-- The same ordered trace records the changed header Bit and either
outward position, even though the written round boundaries differ. -/
theorem afterRepeat_mem (right : Bool) :
    (.ok ((if right then 1 else 0), encodeBit (bit false)), afterRepeat right) ∈
      (observe one false).outcomes :=
  afterRepeat_mem_proof right

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Regrouping
