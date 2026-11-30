module

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.MinimalRepair.Thms

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Tests

open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

open DefaultBoundary (direct withAlias)

private def swapped : Spelling ⟨false, true, true, true⟩ :=
  ⟨.ask false (.read 0) (.ask true (.read 0) (.ret 2 0) (.ret 1 0)) (.ret 0 0), rfl⟩

example : direct.written ≠ withAlias.written := by
  intro equal
  have row : direct.body.region id = withAlias.body.region id :=
    congrFun (eq_of_heq (Region.cfg.inj equal).2.2) 0
  cases row

example : Eqv false [Bit] direct.written withAlias.written [Bit, Bit] :=
  (direct.replay_iff_observe withAlias).2
    DefaultBoundary.same_trace.symm

example : ¬ Paper.Eqv [Bit] withAlias.written direct.written [Bit, Bit] :=
  DefaultBoundary.not_default

example : WithAdministrativeReturns.Eqv false [Bit] withAlias.written direct.written [Bit, Bit] :=
  DefaultBoundary.administrative_replay

/-- The first exchange takes the self edge and changes the state. The next
first request therefore queries true. Both positions are reachable with the
same payload and different final reply tags. -/
example (right : Bool) :
    (Except.ok ((if right then 1 else 0), encodeBit (bit false)),
      FreeMonoid.of (event false false (true, true)) *
        (FreeMonoid.of (event false true (false, true)) *
          FreeMonoid.of (event true true (right, false)))) ∈ (observe withAlias.written false).outcomes := by
  cases right
  · exact withAlias.backedge_mem false true true false false
  · exact withAlias.backedge_mem false true true true false

example : ¬ Eqv false [Bit] direct.written swapped.written [Bit, Bit] := by
  intro replay
  have eq := direct.poll_eq_of_observe swapped (observe_eq_of_eqv replay false)
  cases eq

example : ¬ WithConstructorCaseOperands.Eqv [Bit] MinimalRepair.withNestedLet.written direct.written Exits :=
  MinimalRepair.nested_ne_constructor

example : WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] MinimalRepair.withNestedLet.written
    direct.written Exits :=
  (MinimalRepair.replay_iff_observe _ _).2 MinimalRepair.nested_same_trace

example : ¬ Valid direct.written_typed.hasType swapped.written_typed.hasType := by
  intro h
  have eq := direct.poll_eq_of_observe swapped (observe_eq_of_valid h false)
  cases eq

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Tests
