module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Replay
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Reflection

/-! # Prefix completeness at an arbitrary finite list of ordered Bit exits

The original labels and payloads are retained by the erased evaluator.
Packing assigns each position its own tag. Native replay uses the
capture-free packed readback and finite-class uniformity on the headers,
followed by the standard outward decoder. Prefixes reveal requests at
nonterminating rows, and successful observations reveal the exact
ordinal of the exit as well as the payload.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat} {s : Table K m} {t : Table L m}

/-- Literal packing leaves the local positions intact and tags each
outward position with the corresponding constructor of the packed sum. -/
theorem Table.packExits_shape (t : Table K m) :
    t.source.packExits = .cfg t.entry (K+1) t.packedBlocks :=
  packed_shape_proof t

/-- A row map replays between the two literal, ordered endpoints. -/
theorem RowMap.replay {f} (h : RowMap s t f) :
    WithPhaseUniformity.Eqv false [Bit] s.source t.source (Bits m) :=
  map_replay_proof h

theorem Bisimulation.replay {R} (h : Bisimulation s t R) :
    WithPhaseUniformity.Eqv false [Bit] s.source t.source (Bits m) :=
  bisim_replay_proof h

/-- The same row relation matches each exit by position. No exit access
is required. -/
theorem bisimulation_of_prefix (h : prefixObserve s.source false = prefixObserve t.source false) :
    ∃ R, Bisimulation s t R :=
  of_prefix_proof h

theorem prefix_eq_iff_bisimulation :
    (∀ q, prefixObserve s.source q = prefixObserve t.source q) ↔ ∃ R, Bisimulation s t R :=
  ⟨fun h => bisimulation_of_prefix (h false), fun ⟨_, b⟩ =>
    prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false b.replay s.source_typed.hasType t.source_typed.hasType)⟩

theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve s.source q = prefixObserve t.source q) ↔
      WithPhaseUniformity.Eqv false [Bit] s.source t.source (Bits m) :=
  ⟨fun h => by
    obtain ⟨_, b⟩ := bisimulation_of_prefix (h false)
    exact b.replay,
    fun h => prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false h s.source_typed.hasType t.source_typed.hasType)⟩

theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve s.source q = prefixObserve t.source q) ↔
      Valid s.source_typed.hasType t.source_typed.hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 h) _ _, prefix_eq_of_valid⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
