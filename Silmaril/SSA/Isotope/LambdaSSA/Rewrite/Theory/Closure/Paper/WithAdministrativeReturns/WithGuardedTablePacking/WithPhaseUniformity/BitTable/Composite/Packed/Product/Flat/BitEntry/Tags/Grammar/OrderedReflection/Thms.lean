module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.Common
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.Replay

/-! # Reflection of complete ordered traces for live, latest-reply Bit tables

Every row asks its opcode on the carried Bit. The reply tag selects an
arm and the reply payload is forwarded unchanged. The outward
continuation sends the final payload to one of two ordered Unit exits.

Exit access is required on the left at every reachable row. It provides
a completion that exposes the opcode at each reachable pair. The first
event identifies the reply tag and payload, so cancellation checks both
arms; an immediate exit has an empty suffix, and a jump must ask again.
The common table enumerates exactly the pairs reached by shared jumps.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open ClosedTail.Example (UnitExits exitRoute exitRoute_typed)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L : Nat} {d : NTable K} {e : NTable L}

/-- Original ordered observations at both input Bits give a common
reachable table. The proof uses the initial observation at `false`;
at each jump the recorded reply determines the next query. -/
theorem common_of_trace_eq
    (entry : ∀ q, observe (d.withExit exitRoute) q = observe (e.withExit exitRoute) q)
    (access : ∀ i, d.Reachable i → ExitAccess d i) :
    Nonempty (CommonReachable d e) :=
  common_of_trace_eq_proof entry access

/-- When all written rows are reachable, both projections are surjective
and the finite-fiber replay theorem applies to the literal endpoints. -/
theorem CommonReachable.replay_of_all_reachable (common : CommonReachable d e)
    (allD : ∀ i, d.Reachable i) (allE : ∀ j, e.Reachable j) :
    WithPhaseUniformity.Eqv false [Bit] (d.withExit exitRoute) (e.withExit exitRoute) UnitExits :=
  (FiniteFibers.replay_withExit common.left_simulation
    (fun i => (common.left_image i).2 (allD i)) exitRoute_typed).symm.trans
    (FiniteFibers.replay_withExit common.right_simulation (fun j => (common.right_image j).2 (allE j)) exitRoute_typed)

/-- A common reachable table gives native replay even if the written
endpoints have unreachable rows, by the existing grammar bisimulation
theorem followed by substitution of the shared ordered continuation. -/
theorem CommonReachable.replay (common : CommonReachable d e) :
    WithPhaseUniformity.Eqv false [Bit] (d.withExit exitRoute) (e.withExit exitRoute) UnitExits :=
  replay_of_common_proof common

/-- Original ordered trace equality and native replay coincide on the
specified grammar with termination access, in the opt-in theory. -/
theorem trace_eq_iff_replay (access : ∀ i, d.Reachable i → ExitAccess d i) :
    (∀ q, observe (d.withExit exitRoute) q = observe (e.withExit exitRoute) q) ↔
      WithPhaseUniformity.Eqv false [Bit] (d.withExit exitRoute) (e.withExit exitRoute) UnitExits :=
  ⟨fun h => (common_of_trace_eq h access).elim CommonReachable.replay,
    fun h => observe_eq_of_valid (WithPhaseUniformity.valid_of_eqv false h
      (d.withExit_typed exitRoute_typed).hasType (e.withExit_typed exitRoute_typed).hasType)⟩

/-- The reachable row simulations characterize the same original trace
equality under termination access. Soundness of a supplied witness
works without the access premise. -/
theorem trace_eq_iff_common (access : ∀ i, d.Reachable i → ExitAccess d i) :
    (∀ q, observe (d.withExit exitRoute) q = observe (e.withExit exitRoute) q) ↔
      Nonempty (CommonReachable d e) :=
  ⟨fun h => common_of_trace_eq h access,
    fun ⟨common⟩ => (trace_eq_iff_replay access).2 common.replay⟩

/-- The same trace equality characterizes validity in the already
supported model class, by replay soundness and the typed-to-erased trace comparison. -/
theorem trace_eq_iff_valid (access : ∀ i, d.Reachable i → ExitAccess d i) :
    (∀ q, observe (d.withExit exitRoute) q = observe (e.withExit exitRoute) q) ↔
      Valid (d.withExit_typed exitRoute_typed).hasType (e.withExit_typed exitRoute_typed).hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false ((trace_eq_iff_replay access).1 h) _ _,
    observe_eq_of_valid⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
