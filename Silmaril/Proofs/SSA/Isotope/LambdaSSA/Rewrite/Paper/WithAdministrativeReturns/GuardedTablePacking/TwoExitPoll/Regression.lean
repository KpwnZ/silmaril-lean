module

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Tests

open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

private def plain : Spelling ⟨false, true, true, false⟩ :=
  ⟨.ask false (.read 0) (.ask true (.read 0) (.ret 1 0) (.ret 2 0)) (.ret 0 0), rfl⟩

private def withAlias : Spelling ⟨false, true, true, false⟩ :=
  ⟨.letBit (.ret 0 0)
    (.ask false (.known false 0 2) (.letUnit (.ask true (.read 0) (.ret 1 0) (.ret 2 0))) (.ret 0 0)), rfl⟩

private def swapped : Spelling ⟨false, true, true, true⟩ :=
  ⟨.ask false (.read 0) (.ask true (.read 0) (.ret 2 0) (.ret 1 0)) (.ret 0 0), rfl⟩

example : plain.written ≠ withAlias.written := by
  intro equal
  have row : plain.body.region id = withAlias.body.region id :=
    congrFun (eq_of_heq (Region.cfg.inj equal).2.2) 0
  cases row

example : Eqv false [Bit] plain.written withAlias.written [Bit, Bit] :=
  (plain.replay_iff_observe withAlias).2
    (funext fun g => (plain.observe_eq_iter g).trans (withAlias.observe_eq_iter g).symm)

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

example : ¬ Eqv false [Bit] plain.written swapped.written [Bit, Bit] := by
  intro replay
  have eq := plain.poll_eq_of_observe swapped (observe_eq_of_eqv replay false)
  cases eq

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Tests
