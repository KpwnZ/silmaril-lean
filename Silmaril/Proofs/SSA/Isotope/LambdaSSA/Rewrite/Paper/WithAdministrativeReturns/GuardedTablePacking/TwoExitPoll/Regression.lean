module

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.MinimalRepair.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.ReplyDispatch.Thms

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

namespace ReplyDispatch

private def forward : Poll := ⟨false, true, true, false⟩
private def reverse : Poll := ⟨true, false, false, true⟩

private def shared : TwoExitPoll.ReplyDispatch.Schedule := ⟨true, forward, forward⟩
private def branched : TwoExitPoll.ReplyDispatch.Schedule := ⟨true, forward, reverse⟩

private def forwardCode {n : Nat} : Code 3 (n + 1) :=
  .ask false (.read 0) (.ask true (.read 0) (.ret 1 0) (.ret 2 0)) (.ret 0 0)

private def reverseCode {n : Nat} : Code 3 (n + 1) :=
  .ask true (.read 0) (.ret 0 0) (.ask false (.read 0) (.ret 2 0) (.ret 1 0))

/-- Each reply arm of the producer returns the actual payload to the same
continuation. The first visible request is inside the term scrutinee. -/
private def withProducer : TwoExitPoll.ReplyDispatch.Spelling shared :=
  ⟨.letBit (.ask true (.read 0) (.ret 0 0) (.ret 0 0)) forwardCode, rfl⟩

private def withSplit : TwoExitPoll.ReplyDispatch.Spelling shared :=
  ⟨.ask true (.read 0) forwardCode forwardCode, rfl⟩

private def withDifferentRight : TwoExitPoll.ReplyDispatch.Spelling branched :=
  ⟨.ask true (.read 0) forwardCode reverseCode, rfl⟩

example : ¬ (withProducer.body.normalize id).exitOrder.Nodup := by decide

example : WithAdministrativeReturns.Eqv false [Bit] withProducer.written withSplit.written Exits :=
  (withProducer.replay_iff_observe withSplit).2
    (funext fun g => (withProducer.observe_eq_iter g).trans (withSplit.observe_eq_iter g).symm)

example : ¬ Valid withProducer.written_typed.hasType withDifferentRight.written_typed.hasType := by
  intro h
  have eq := withProducer.schedule_eq_of_observe withDifferentRight (observe_eq_of_valid h false)
  have right := congrArg TwoExitPoll.ReplyDispatch.Schedule.right eq
  cases right

example {a : Poll} (p : Spelling a) : observe withProducer.written false ≠ observe p.written false := by
  intro equal
  have short := p.accept_mem false false false false
  rw [← equal] at short
  have long := withProducer.trace_length_ge short
  simp at long

/-- The request inside the producer runs once per round. The first round
changes the state on the backedge, and the next round starts the dispatch
again on that new state. The last reply selects either same-typed exit. -/
example (out : Bool) :
    (.ok ((if out then 1 else 0), encodeBit (bit false)),
      (FreeMonoid.of (event true false (false, true)) *
        FreeMonoid.of (event false true (true, true))) *
      (FreeMonoid.of (event true true (true, false)) *
        (FreeMonoid.of (event false false (false, true)) * FreeMonoid.of (event true true (out, false))))) ∈
      (observe withProducer.written false).outcomes := by
  cases out
  · exact withProducer.backedge_mem false false true true true false true false false
  · exact withProducer.backedge_mem false false true true true false true true false

end ReplyDispatch

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Tests
