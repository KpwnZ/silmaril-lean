module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.Common
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.PrefixModel

/-! # Prefix reflection at the same literal ordered endpoints

The request-prefix model adds a pending-request observation to the
four-reply interpretation. It has the same strong Elgot Freyd and
coherence hypotheses used by `Valid`. A pending request reveals the
opcode even if the row has no complete run. The completed portion of
the log records both the tag and payload needed to cancel an exchange.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open Paper.WithCaseBind.BitQuery (signature)
open ClosedTail.Example (UnitExits exitRoute exitRoute_typed)
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open TwoExitPoll (Atoms encodeBit encodeAnswer)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive region)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K L : Nat} {d : NTable K} {e : NTable L}

/-- The canonical lawful Elgot Kleisli interpretation supplies the coherence,
central unit, and shared tensor needed by replay soundness. Compatibility
at the two constructor queries covers every typed primitive argument. -/
theorem erased_eq_of_valid_requests {M : Type → Type}
    [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
    {r s : Region signature.Instr} {L : LCtx (Ty Empty)}
    {hr : HasType [Bit] r L} {hs : HasType [Bit] s L} (valid : Valid hr hs) (q : Bool)
    (request : Bool → value Bit → M (value Answer))
    (raw : Primitive M signature.Instr (Sigma Atoms))
    (badTerm : M (Value (Sigma Atoms))) (badRegion : M TwoExitPoll.Result)
    (compatible : ∀ opcode b, raw (.ask opcode) (encodeBit (bit b)) =
      request opcode (bit b) >>= pure ∘ encodeAnswer) :
    region badTerm badRegion raw (extend (fun _ => .unit) (encodeBit (bit q))) r =
      region badTerm badRegion raw (extend (fun _ => .unit) (encodeBit (bit q))) s :=
  erased_eq_of_valid_requests_proof valid q request raw badTerm badRegion compatible

/-- The literal ordered evaluator with the prefix interpretation is a
test of validity in the existing coherent shared-tensor model class. -/
theorem prefix_eq_of_valid {r s : Region signature.Instr} {Λ : LCtx (Ty Empty)}
    {hr : HasType [Bit] r Λ} {hs : HasType [Bit] s Λ} (h : Valid hr hs) (q : Bool) :
    prefixObserve r q = prefixObserve s q :=
  prefix_eq_of_valid_proof h q

/-- Prefix and return observations at the original entry suffice even
when some reachable rows cannot reach an exit. -/
theorem common_of_prefix_eq
    (entry : prefixObserve (d.withExit exitRoute) false = prefixObserve (e.withExit exitRoute) false) :
    Nonempty (CommonReachable d e) :=
  common_of_prefix_eq_proof entry

theorem prefix_eq_iff_common :
    (∀ q, prefixObserve (d.withExit exitRoute) q = prefixObserve (e.withExit exitRoute) q) ↔
      Nonempty (CommonReachable d e) :=
  ⟨fun h => common_of_prefix_eq (h false), fun ⟨common⟩ =>
    prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false common.replay
      (d.withExit_typed exitRoute_typed).hasType (e.withExit_typed exitRoute_typed).hasType)⟩

theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve (d.withExit exitRoute) q = prefixObserve (e.withExit exitRoute) q) ↔
      WithPhaseUniformity.Eqv false [Bit] (d.withExit exitRoute) (e.withExit exitRoute) UnitExits :=
  ⟨fun h => (prefix_eq_iff_common.1 h).elim CommonReachable.replay,
    fun h => prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false h
      (d.withExit_typed exitRoute_typed).hasType (e.withExit_typed exitRoute_typed).hasType)⟩

theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve (d.withExit exitRoute) q = prefixObserve (e.withExit exitRoute) q) ↔
      Valid (d.withExit_typed exitRoute_typed).hasType (e.withExit_typed exitRoute_typed).hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 h) _ _, prefix_eq_of_valid⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
