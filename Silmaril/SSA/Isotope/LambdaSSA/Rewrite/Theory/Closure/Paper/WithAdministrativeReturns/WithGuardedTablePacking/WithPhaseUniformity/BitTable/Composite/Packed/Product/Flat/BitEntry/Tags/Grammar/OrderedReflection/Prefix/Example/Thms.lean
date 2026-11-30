module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.PrefixExample

/-! # A productive exit and a reachable nonterminating visible arm -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection.PrefixExample

open TwoExitPoll (observe)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open ClosedTail.Example (exitRoute_typed UnitExits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem loop_reachable (label : Bool) : (table label).Reachable 1 := .jump (tag := false) .entry rfl

theorem loop_backedge (label tag : Bool) : (table label).branch 1 tag = .goto 1 := by
  cases tag <;> rfl

theorem no_loop_access (label : Bool) : ¬ ExitAccess (table label) 1 :=
  no_loop_access_proof label

/-- Both literal regions have equal complete ordered traces at every input. -/
theorem complete_eq (q : Bool) : observe (written false) q = observe (written true) q :=
  complete_eq_proof q

theorem productive (label q out : Bool) :
    (.ok ((if out then 1 else 0), .unit), FreeMonoid.of (event false q (true,out))) ∈
      (observe (written label) q).outcomes :=
  productive_proof label q out

theorem loop_prefix (q : Bool) :
    (.error false, loopWord q) ∈ (prefixObserve (written false) q).outcomes :=
  loop_prefix_proof q

theorem loop_prefix_absent (q : Bool) :
    (.error false, loopWord q) ∉ (prefixObserve (written true) q).outcomes :=
  loop_prefix_absent_proof q

theorem prefix_ne (q : Bool) : prefixObserve (written false) q ≠ prefixObserve (written true) q :=
  fun eq => loop_prefix_absent q (eq ▸ loop_prefix q)

theorem no_common : ¬ Nonempty (CommonReachable (table false) (table true)) :=
  fun h => prefix_ne false (prefix_eq_iff_common.2 h false)

theorem not_valid :
    ¬ Valid ((table false).withExit_typed exitRoute_typed).hasType
      ((table true).withExit_typed exitRoute_typed).hasType :=
  fun h => prefix_ne false (prefix_eq_of_valid h false)

theorem no_replay : ¬ WithPhaseUniformity.Eqv false [Bit] (written false) (written true) UnitExits :=
  fun h => prefix_ne false (prefix_eq_iff_replay.2 h false)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection.PrefixExample
