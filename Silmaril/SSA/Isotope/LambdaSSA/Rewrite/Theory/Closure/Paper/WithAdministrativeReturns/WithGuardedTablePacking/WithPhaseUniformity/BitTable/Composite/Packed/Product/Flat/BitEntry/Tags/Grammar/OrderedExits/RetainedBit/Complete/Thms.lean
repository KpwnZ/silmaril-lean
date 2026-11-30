module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.SplitReplay.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Complete.Common
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Complete.Replay

/-! # Prefix completeness for the retained-Bit fragment

Each original row makes one request. Its query and each reply arm may
depend on the incoming Bit. Local transfers carry a computed Bit and
outward transfers preserve the ordinal and payload of the selected exit.

The original prefix and ordered-return observations recover a finite
common residual graph reachable from both public inputs. Its two maps
may miss unreachable states of the split graphs. Packed class-map
uniformity and guarded readback give native replay at the original CFGs.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L N M m : Nat} {t : Table K m} {u : Table L m}
variable {g : ResidualGraph N m} {h : ResidualGraph M m}

/-- Replay for a map of Unit rows that preserves both public entries.
The target may have rows outside the image. -/
theorem ResidualMap.replay {f : Fin (N+1) → Fin (M+1)} (sim : ResidualMap g h f)
    (entry : Bool → Fin (N+1)) (entry' : Bool → Fin (M+1)) (same : ∀ b, f (entry b) = entry' b) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter entry) (h.enter entry') (Bits m) :=
  residual_replay_proof sim entry entry' same

/-- The residual graph uses the literal labeling of the split CFG. -/
theorem Table.split_eq_residual (t : Table K m) (i : Fin (K+1)) :
    t.split i = t.residualGraph.enter (fun q => residualIndex (i,q)) :=
  split_graph_proof t i

/-- Restrict a bisimulation to synchronized pairs reachable from the
two public input pairs, and number those pairs as literal Unit rows. -/
theorem common_of_bisimulation {R : State K → State L → Prop} (bis : Bisimulation t u R)
    (start : ∀ q, R (t.start,q) (u.start,q)) : Nonempty (CommonResidual t u) :=
  common_of_bisimulation_proof bis start

theorem CommonResidual.replay (c : CommonResidual t u) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  common_replay_proof c

theorem common_of_prefix (eq : ∀ q, prefixObserve t.source q = prefixObserve u.source q) :
    Nonempty (CommonResidual t u) :=
  let ⟨_, bis, entry⟩ := bisimulation_of_prefix eq
  common_of_bisimulation bis entry

/-- Prefix and ordered-return equality at both inputs characterizes
native replay for the literal retained-Bit CFGs in the opt-in theory.
No exit-access premise is needed. -/
theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  ⟨fun eq => (common_of_prefix eq).elim CommonResidual.replay,
    fun replay => prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false replay
      t.source_typed.hasType u.source_typed.hasType)⟩

theorem prefix_eq_iff_common :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔ Nonempty (CommonResidual t u) :=
  ⟨common_of_prefix, fun ⟨c⟩ => prefix_eq_iff_replay.2 c.replay⟩

/-- Validity uses the existing coherent shared-tensor Elgot Freyd
model class tested by the ordered prefix model. -/
theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  ⟨fun eq => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 eq) _ _, prefix_eq_of_valid⟩

theorem replay_iff_valid :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  prefix_eq_iff_replay.symm.trans prefix_eq_iff_valid

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
