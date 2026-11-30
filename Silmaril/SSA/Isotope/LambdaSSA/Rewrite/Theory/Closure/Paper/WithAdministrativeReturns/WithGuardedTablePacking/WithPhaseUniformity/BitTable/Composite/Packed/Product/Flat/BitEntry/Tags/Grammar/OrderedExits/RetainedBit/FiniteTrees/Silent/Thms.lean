module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Replay

/-! # Native elimination of ranked silent paths

The written headers have arbitrary positions in two nonempty blocks.
A block of silent headers is solved by its rank on header and payload
pairs, with observable requests and ordered returns as its exits.
The request block then uses the finite-tree outlining theorem. The
literal normalized entry selects its own request or return on each
public input Bit.

The finite-tree reflection bridge expects two request entries sharing
one opcode. Elimination here permits direct returns and independent
request opcodes. Reflection for those entries would require comparing
their selected behaviors and combining separate entry derivations
under the public Bit case.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {V S m : Nat}

theorem Table.enter_typed (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  .cfg (fun _ => Bit) (.br (at_header i) (.var (i := 0) rfl))
    (fun j => (t.program j).written_typed emptyHistory)

theorem Table.source_typed (t : Table V S m) : ValueBranches [Bit] t.source (Bits m) :=
  t.enter_typed t.start

/-- Native replay at the original and normalized literal CFGs, with
the original ordered exits and both public Bit inputs. -/
theorem Table.normalize_replay (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.normalized i) (Bits m) :=
  normalize_replay_proof t i

theorem Table.normalize_valid (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    Valid (t.enter_typed i).hasType (t.normalized_typed i).hasType :=
  WithPhaseUniformity.valid_of_eqv false (WithPhaseUniformity.ofTablePacking false (t.normalize_replay i))
    (t.enter_typed i).hasType (t.normalized_typed i).hasType

theorem Table.prefix_normalized (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool) :
    prefixObserve (t.enter i) b = prefixObserve (t.normalized i) b :=
  prefix_eq_of_valid (t.normalize_valid i) b

/-- Reflection reduces to replay at normalized CFGs with their
literal selected entries. -/
theorem replay_iff_normalized {V' S' : Nat} (t : Table V S m) (u : Table V' S' m) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      WithPhaseUniformity.Eqv false [Bit] (t.normalized t.start) (u.normalized u.start) (Bits m) :=
  let l := WithPhaseUniformity.ofTablePacking false (t.normalize_replay t.start)
  let r := WithPhaseUniformity.ofTablePacking false (u.normalize_replay u.start)
  ⟨fun e => l.symm.trans (e.trans r), fun e => l.trans (e.trans r.symm)⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
