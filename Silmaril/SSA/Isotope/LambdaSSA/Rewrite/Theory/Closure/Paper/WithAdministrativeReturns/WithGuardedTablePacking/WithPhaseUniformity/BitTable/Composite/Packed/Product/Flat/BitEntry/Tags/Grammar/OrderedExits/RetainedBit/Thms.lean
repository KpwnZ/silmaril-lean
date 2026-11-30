module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Specialization
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Reflection

/-! # Native and operational specialization of retained-Bit rows

The native result uses one pure case per original header, dispatching to
the two constant-query residual bodies. The physically split CFG has
a separate Unit label for each pair of header and incoming Bit. Its
comparison here is at the original prefix and ordered-return model.
The homogeneous row-map replay theorem does not compare these two CFGs:
their local parameter types differ. A native comparison by guarded
readback would still need the packed dispatchers and entries to commute
along the regrouping from each Bit summand to its two Unit tags.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open TwoExitPoll (Result)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat}

/-- Pure case η at the incoming Bit and constructor beta for the
actual primitive operand give native specialization of each written row. -/
theorem Table.block_replay (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit,Bit] (t.block i) (t.dispatch i) (Bits (K+1) ++ Bits m) :=
  block_proof t i

/-- Native specialization at the literal CFG entry, with both public
inputs and the original ordered exits. -/
theorem Table.specialize_replay (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.specialized i) (Bits m) :=
  specialize_proof t i

/-- The original erased evaluator agrees with the residual transition
system, including pending requests and exact numbered return payloads. -/
theorem Table.prefix_state (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    prefixObserve (t.enter i) q = iter t.step (i,q) :=
  (prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false
    (WithPhaseUniformity.ofTablePacking false (t.specialize_replay i))
    (t.enter_typed i).hasType (t.specialized_typed i).hasType) q).trans (grouped_prefix_proof t i q)

/-- At either public input the original CFG and the literal Unit-row
CFG give the same prefix and ordered-return observations. -/
theorem Table.prefix_split (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    prefixObserve (t.enter i) q = prefixObserve (t.split i) q :=
  (t.prefix_state i q).trans (split_prefix_proof t i q).symm

theorem Table.prefix_outcomes (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    (prefixObserve (t.enter i) q).outcomes = t.observations (i,q) :=
  congrArg Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (t.prefix_state i q)

/-- A completed exchange exposes the actual query and both reply
fields, leaving the selected ordered return or the target residual. -/
theorem Table.exchange (t : Table K m) (s : State K) (tag pl : Bool)
    (r : Except Bool Result) (w : Word) :
    (r, FreeMonoid.of (event (t.label s.1) (t.query s.1 s.2) (tag,pl)) * w) ∈ t.observations s ↔
      (r,w) ∈ t.after (follow (t.action s.1 s.2 tag pl)) :=
  exchange_proof t s tag pl r w

/-- Equality of residual observations is a bisimulation. A pending
request distinguishes further feedback from an immediate return, so
no path to an exit is required. -/
theorem residual_bisimulation (t : Table K m) (u : Table L m) :
    Bisimulation t u (fun s v => t.observations s = u.observations v) :=
  residual_bisimulation_proof t u

/-- The relation recovered from the original literal observations
relates both pairs of public entries. It matches computed queries and
all four replies at the specialized states. -/
theorem bisimulation_of_prefix {t : Table K m} {u : Table L m}
    (h : ∀ q, prefixObserve t.source q = prefixObserve u.source q) :
    ∃ R, Bisimulation t u R ∧ ∀ q, R (t.start,q) (u.start,q) :=
  ⟨_, residual_bisimulation t u, fun q => by
    rw [← t.prefix_outcomes, ← u.prefix_outcomes]
    exact congrArg Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (h q)⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
