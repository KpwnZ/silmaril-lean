module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Nested.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Nested.Reflection

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Nested.Transfer

/-! # Native outlining and prefix completeness for two requests per row

The first reply tag selects whether to request again. On that path the
finite residual index retains the incoming Bit and first payload. The
second request uses that index for a constant query, and its reply
actions can return any ordered Bit exit or select an original residual
header with a computed Bit. Both public input constructors are preserved.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat}

/-- Replay from the written nested CFG to the literal one-request Unit
graph uses pure case specialization, packed-state regrouping, and the
default Paper outlining equation followed by guarded readback. -/
theorem Table.outline_replay (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.outlined i) (Bits m) :=
  outline_replay_proof t i

theorem Table.prefix_outlined (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    prefixObserve (t.enter i) q = prefixObserve (t.outlined i) q :=
  prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false
    (WithPhaseUniformity.ofTablePacking false (t.outline_replay i)) (t.enter_typed i).hasType (t.outlined_typed i).hasType) q

variable {t : Table K m} {u : Table L m}

/-- Both ordered prefix observations characterize native replay at
the original nested endpoints in the opt-in phase-uniformity theory. -/
theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  ⟨replay_of_prefix_proof, fun replay => prefix_eq_of_valid
    (WithPhaseUniformity.valid_of_eqv false replay t.source_typed.hasType u.source_typed.hasType)⟩

/-- The existing coherent shared-tensor model class suffices to test
replay. Neither theorem requires access to an exit. -/
theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  ⟨fun eq => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 eq) _ _, prefix_eq_of_valid⟩

theorem replay_iff_valid :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  prefix_eq_iff_replay.symm.trans prefix_eq_iff_valid

/-- Reflect observations between Unit-row graphs when the two public
entries of each graph share an opcode. Their queries and actions may differ. -/
theorem residual_prefix_replay {N M : Nat}
    {g : ResidualGraph N m} {h : ResidualGraph M m}
    {a : Bool → Fin (N+1)} {b : Bool → Fin (M+1)}
    (ag : g.opcode (a false) = g.opcode (a true)) (bh : h.opcode (b false) = h.opcode (b true))
    (obs : ∀ q, prefixObserve (g.enter a) q = prefixObserve (h.enter b) q) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) :=
  residual_prefix_replay_proof ag bh obs

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
